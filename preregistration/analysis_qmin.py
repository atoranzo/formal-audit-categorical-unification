
"""Analisis Q_min segun preregistro v3. Ejecutar UNA vez: python analysis_qmin.py <sedation-restingstate.zip>
Solo se abren las senales de los 7 participantes informativos."""
import sys, io, zipfile, numpy as np
from scipy.optimize import minimize
from scipy.signal import decimate
import scipy.io as sio

EPS=0.005; NULL_REPS=200; MIN_TESTABLE=5; COND_MAX=1e8; Q=10; TRIM=2; SEED=20261211
INFORMATIVE={2:[(2,3),(1,3)],4:[(2,3),(1,3)],5:[(1,2),(1,3)],6:[(2,3),(1,3)],8:[(1,2),(1,3)],10:[(2,3),(1,3)],17:[(1,3)]}

def bipartitions(n):
    return [[i for i in range(n) if (m>>i)&1] for m in range(1,2**(n-1))]

def J_gauss(A,E,P):
    n=A.shape[0]; ldE=np.linalg.slogdet(E)[1]; best=np.inf
    for S in bipartitions(n):
        side=np.zeros(n,bool); side[S]=True
        within=(side[:,None]==side[None,:]); cross=np.where(within,0.0,A); free=np.where(within)
        def f(x):
            M=cross.copy(); M[free]=x
            Sm=E+M@P@M.T; s,ld=np.linalg.slogdet(Sm)
            g=2*np.linalg.solve(Sm,M@P)
            return 0.5*(ld-ldE),0.5*g[free]
        r=minimize(f,np.zeros(len(free[0])),jac=True,method="L-BFGS-B")
        best=min(best,r.fun)
    return max(best,0.0)

def fit_var1(X):
    n=X.shape[2]; Xp=X[:,:-1].reshape(-1,n); Y=X[:,1:].reshape(-1,n)
    mu=X.reshape(-1,n).mean(0); Xp=Xp-mu; Y=Y-mu
    A=np.linalg.lstsq(Xp,Y,rcond=None)[0].T
    P=np.cov((X.reshape(-1,n)-mu).T); R=Y-Xp@A.T
    return A,np.cov(R.T),P,R.reshape(X.shape[0],X.shape[1]-1,n)

def markov_stat(Rr):
    n=Rr.shape[2]; a=Rr[:,1:].reshape(-1,n); b=Rr[:,:-1].reshape(-1,n); N=len(a)
    S0=np.cov(Rr.reshape(-1,n).T); S1=a.T@b/N; Ld=np.linalg.cholesky(S0)
    M=np.linalg.solve(Ld,S1)@np.linalg.inv(Ld.T)
    return N*np.sum(M**2)

def null_threshold(A,E,ne,Lep,rng,reps=NULL_REPS):
    n=A.shape[0]; Lc=np.linalg.cholesky(E); T=ne*Lep; z=np.zeros((reps,n)); out=np.zeros((T,reps,n))
    for t in range(T+300):
        z=z@A.T+rng.standard_normal((reps,n))@Lc.T
        if t>=300: out[t-300]=z
    st=[markov_stat(fit_var1(out[:,r,:].reshape(ne,Lep,n))[3]) for r in range(reps)]
    return np.quantile(st,0.95)

def analyse_condition(X,rng):
    if np.linalg.cond(np.cov(X.reshape(-1,X.shape[2]).T))>COND_MAX: return None
    A,E,P,Rr=fit_var1(X); stat=markov_stat(Rr); thr=null_threshold(A,E,X.shape[0],X.shape[1],rng)
    return dict(J=J_gauss(A,E,P),markov_ok=bool(stat<thr),stat=float(stat),thr=float(thr),n_epochs=X.shape[0])

def run(cond_arrays,informative,rng):
    """cond_arrays: {participante:{nivel:(epocas,muestras,6)}}"""
    rows=[]; res={}
    for p,edges in informative.items():
        for lv in sorted({l for e in edges for l in e}):
            res[(p,lv)]=analyse_condition(cond_arrays[p][lv],rng)
        for a,b in edges:
            ra,rb=res[(p,a)],res[(p,b)]
            if ra is None or rb is None: rows.append((p,a,b,None,"inviable")); continue
            if not (ra["markov_ok"] and rb["markov_ok"]): rows.append((p,a,b,rb["J"]-ra["J"],"no_testable")); continue
            rows.append((p,a,b,rb["J"]-ra["J"],"falsa" if rb["J"]>ra["J"]+EPS else "ok"))
    testable=[r for r in rows if r[4] in ("falsa","ok")]; fals=[r for r in rows if r[4]=="falsa"]
    verdict="FALSADO" if fals else ("NO FALSADO" if len(testable)>=MIN_TESTABLE else "NO CONCLUYENTE")
    return dict(verdict=verdict,testable=len(testable),falsified=fals,rows=rows)

# ---------- datos reales ----------
def roi_groups(labels,X,Y):
    """Montaje por archivo, solo con coordenadas EEGLAB (X anterior, Y izquierda). Devuelve 6 listas de indices."""
    X=np.asarray(X,float); Y=np.asarray(Y,float); keep=np.abs(Y)>0.1*np.abs(Y).max(); groups=[]
    for sign in (1,-1):
        idx=np.where(keep&(np.sign(Y)==sign))[0]; q=np.quantile(X[idx],[1/3,2/3]); g=np.searchsorted(q,X[idx])
        for k in range(3): groups.append(idx[g==k])
    return groups

def condition_array(fdt_bytes,nb,pnts,trials,groups):
    d=np.frombuffer(fdt_bytes,dtype="<f4").reshape((nb,pnts,trials),order="F").astype(float)
    roi=np.stack([d[g].mean(0) for g in groups],axis=-1)      # (pnts, trials, 6)
    roi=np.transpose(roi,(1,0,2))                              # (trials, pnts, 6)
    dec=decimate(roi,Q,ftype="fir",zero_phase=True,axis=1)
    return dec[:,TRIM:-TRIM,:]

def load_real(zip_path,informative):
    import h5py
    zf=zipfile.ZipFile(zip_path); base="Sedation-RestingState/"
    di=sio.loadmat(io.BytesIO(zf.read(base+"datainfo.mat")),squeeze_me=True)["datainfo"]
    sc=lambda a: float(np.ravel(a)[0]); gs=lambda h,r: "".join(chr(int(c)) for c in np.ravel(h[r][()])).strip()
    starts=[i for i in range(len(di)) if int(di[i,1])==1]; assert len(starts)==20
    out={}
    for p in informative:
        out[p]={}
        for lv in sorted({l for e in informative[p] for l in e}):
            name=str(di[starts[p-1]+lv-1,0]); assert int(di[starts[p-1]+lv-1,1])==lv
            with h5py.File(io.BytesIO(zf.read(base+name+".set")),"r") as h:
                g=h["EEG"]; nb=int(sc(g["nbchan"][()])); pn=int(sc(g["pnts"][()])); tr=int(sc(g["trials"][()]))
                cl=g["chanlocs"]; lab=[gs(h,r) for r in cl["labels"][()].ravel()]
                X=[sc(h[r][()]) for r in cl["X"][()].ravel()]; Y=[sc(h[r][()]) for r in cl["Y"][()].ravel()]
            out[p][lv]=condition_array(zf.read(base+name+".fdt"),nb,pn,tr,roi_groups(lab,X,Y))
    return out

if __name__=="__main__":
    rng=np.random.default_rng(SEED)
    arrays=load_real(sys.argv[1],INFORMATIVE)
    r=run(arrays,INFORMATIVE,rng); print(r["verdict"],"| aristas testables:",r["testable"])
    for row in r["rows"]: print(row)
