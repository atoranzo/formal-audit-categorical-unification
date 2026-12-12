"""Analisis Q_min segun preregistro v4. Ejecutar UNA vez: python analysis_qmin_v4.py <sedation-restingstate.zip>
Fase 1: calibracion con los 13 participantes NO informativos (solo certificado, sin J).
Fase 2: solo si la calibracion es realizable, se abren las senales de los 7 participantes informativos."""
import sys, io, zipfile, numpy as np
from scipy.optimize import minimize
from scipy.signal import decimate
import scipy.io as sio

EPS_MIN=0.005; NULL_REPS=200; CAL_NULL_REPS=100; BOOT_REPS=30; MIN_TESTABLE=5; COND_MAX=1e8
Q=10; TRIM=2; SEED=20261212; H_LAGS=10; PMAX_GRID=(4,8,12); CAL_MIN_RATE=0.5
INFORMATIVE={2:[(2,3),(1,3)],4:[(2,3),(1,3)],5:[(1,2),(1,3)],6:[(2,3),(1,3)],8:[(1,2),(1,3)],10:[(2,3),(1,3)],17:[(1,3)]}
CALIBRATION=[1,3,7,9,11,12,13,14,15,16,18,19,20]

def bipartitions(n):
    return [[i for i in range(n) if (m>>i)&1] for m in range(1,2**(n-1))]

def J_gauss(A,E,P):
    n=A.shape[0]; p=A.shape[1]//n; ldE=np.linalg.slogdet(E)[1]; best=np.inf
    for S in bipartitions(n):
        side=np.zeros(n,bool); side[S]=True; sc=np.tile(side,p)
        within=(side[:,None]==sc[None,:]); cross=np.where(within,0.0,A); free=np.where(within)
        def f(x):
            M=cross.copy(); M[free]=x
            Sm=E+M@P@M.T; s,ld=np.linalg.slogdet(Sm)
            g=2*np.linalg.solve(Sm,M@P)
            return 0.5*(ld-ldE),0.5*g[free]
        r=minimize(f,np.zeros(len(free[0])),jac=True,method="L-BFGS-B")
        best=min(best,r.fun)
    return max(best,0.0)

def fit_var(X,p,s=None):
    ne,T,n=X.shape; s=p if s is None else s
    mu=X.reshape(-1,n).mean(0); Xc=X-mu
    Y=Xc[:,s:].reshape(-1,n)
    Z=np.concatenate([Xc[:,s-k:T-k] for k in range(1,p+1)],axis=2).reshape(-1,n*p)
    A=np.linalg.lstsq(Z,Y,rcond=None)[0].T
    R=Y-Z@A.T
    return A,np.cov(R.T),np.cov(Z.T),R.reshape(ne,T-s,n)

def select_order(X,pmax):
    n=X.shape[2]; best=None
    for p in range(1,pmax+1):
        A,E,P,R=fit_var(X,p,s=pmax); N=R.shape[0]*R.shape[1]
        bic=N*np.linalg.slogdet(E)[1]+n*n*p*np.log(N)
        if best is None or bic<best[0]: best=(bic,p)
    return best[1]

def stable(A):
    n=A.shape[0]; p=A.shape[1]//n; C=np.zeros((n*p,n*p)); C[:n]=A
    if p>1: C[n:,:-n]=np.eye(n*(p-1))
    return float(np.max(np.abs(np.linalg.eigvals(C))))<1

def white_stat(R):
    n=R.shape[2]; S0=np.cov(R.reshape(-1,n).T); Li=np.linalg.inv(np.linalg.cholesky(S0)); tot=0.0
    for h in range(1,H_LAGS+1):
        a=R[:,h:].reshape(-1,n); b=R[:,:-h].reshape(-1,n); N=len(a)
        M=Li@(a.T@b/N)@Li.T; tot+=N*np.sum(M**2)
    return tot

def simulate(A,E,ne,T,reps,rng,burn=300):
    n=E.shape[0]; p=A.shape[1]//n; Lc=np.linalg.cholesky(E); tot=ne*T
    hist=np.zeros((reps,n*p)); out=np.empty((tot,reps,n))
    for t in range(tot+burn):
        new=hist@A.T+rng.standard_normal((reps,n))@Lc.T
        hist=np.concatenate([new,hist[:,:-n]],axis=1) if p>1 else new
        if t>=burn: out[t-burn]=new
    return out

def certify(X,p,rng,reps):
    ne,T,n=X.shape; A,E,P,R=fit_var(X,p)
    if not stable(A): return dict(ok=False,reason="inestable",p=p)
    stat=white_stat(R); sim=simulate(A,E,ne,T,reps,rng)
    st=[white_stat(fit_var(sim[:,r,:].reshape(ne,T,n),p)[3]) for r in range(reps)]
    thr=float(np.quantile(st,0.95))
    return dict(ok=bool(stat<thr),stat=float(stat),thr=thr,p=p,A=A,E=E,P=P)

def boot_sd(A,E,ne,T,p,rng):
    n=E.shape[0]; sim=simulate(A,E,ne,T,BOOT_REPS,rng)
    js=[J_gauss(*fit_var(sim[:,r,:].reshape(ne,T,n),p)[:3]) for r in range(BOOT_REPS)]
    return float(np.std(js,ddof=1))

def too_ill(X):
    return np.linalg.cond(np.cov(X.reshape(-1,X.shape[2]).T))>COND_MAX

def calibrate(cal,rng):
    log=[]
    for pmax in PMAX_GRID:
        oks=[]
        for p_,lv_ in ((p,l) for p in cal for l in cal[p]):
            X=cal[p_][lv_]
            if too_ill(X): oks.append(False); continue
            c=certify(X,select_order(X,pmax),rng,CAL_NULL_REPS); oks.append(c["ok"])
        rate=float(np.mean(oks)); log.append((pmax,rate,len(oks))); print("calibracion pmax=%d: %.3f certificadas de %d"%(pmax,rate,len(oks)),flush=True)
        if rate>=CAL_MIN_RATE: return pmax,log
    return None,log

def run(cond_arrays,informative,rng,pmax):
    rows=[]; sel={}
    for p,edges in informative.items():
        for lv in sorted({l for e in edges for l in e}):
            X=cond_arrays[p][lv]; sel[(p,lv)]=None if too_ill(X) else select_order(X,pmax)
        for a,b in edges:
            if sel[(p,a)] is None or sel[(p,b)] is None: rows.append((p,a,b,None,"inviable",None,None)); continue
            pe=max(sel[(p,a)],sel[(p,b)]); Xa,Xb=cond_arrays[p][a],cond_arrays[p][b]
            ca=certify(Xa,pe,rng,NULL_REPS); cb=certify(Xb,pe,rng,NULL_REPS)
            if not (ca["ok"] and cb["ok"]):
                rows.append((p,a,b,None,"no_testable",pe,None)); continue
            Ja=J_gauss(ca["A"],ca["E"],ca["P"]); Jb=J_gauss(cb["A"],cb["E"],cb["P"])
            sa=boot_sd(ca["A"],ca["E"],*Xa.shape[:2],pe,rng); sb=boot_sd(cb["A"],cb["E"],*Xb.shape[:2],pe,rng)
            eps=max(EPS_MIN,2*np.sqrt(sa**2+sb**2)); d=Jb-Ja
            rows.append((p,a,b,float(d),"falsa" if Jb>Ja+eps else "ok",pe,float(eps)))
    testable=[r for r in rows if r[4] in ("falsa","ok")]; fals=[r for r in rows if r[4]=="falsa"]
    verdict="FALSADO" if fals else ("NO FALSADO" if len(testable)>=MIN_TESTABLE else "NO CONCLUYENTE")
    return dict(verdict=verdict,testable=len(testable),falsified=fals,rows=rows)

def descriptive_p1(cond_arrays,informative):
    out=[]
    for p,edges in informative.items():
        for a,b in edges:
            J=[J_gauss(*fit_var(cond_arrays[p][l],1)[:3]) for l in (a,b)]
            out.append((p,a,b,float(J[1]-J[0])))
    return out

# ---------- datos reales (identico a v3) ----------
def roi_groups(labels,X,Y):
    X=np.asarray(X,float); Y=np.asarray(Y,float); keep=np.abs(Y)>0.1*np.abs(Y).max(); groups=[]
    for sign in (1,-1):
        idx=np.where(keep&(np.sign(Y)==sign))[0]; q=np.quantile(X[idx],[1/3,2/3]); g=np.searchsorted(q,X[idx])
        for k in range(3): groups.append(idx[g==k])
    return groups

def condition_array(fdt_bytes,nb,pnts,trials,groups):
    d=np.frombuffer(fdt_bytes,dtype="<f4").reshape((nb,pnts,trials),order="F").astype(float)
    roi=np.stack([d[g].mean(0) for g in groups],axis=-1)
    roi=np.transpose(roi,(1,0,2))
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
    cal_spec={p:[(1,2),(3,4)] for p in CALIBRATION}
    cal=load_real(sys.argv[1],cal_spec)
    pmax,log=calibrate(cal,rng); del cal
    if pmax is None:
        print("NO REALIZABLE: ningun pmax de",PMAX_GRID,"certifica >=",CAL_MIN_RATE,"de la calibracion. No se abren senales informativas."); sys.exit(0)
    print("pmax elegido:",pmax,flush=True)
    arrays=load_real(sys.argv[1],INFORMATIVE)
    r=run(arrays,INFORMATIVE,rng,pmax); print(r["verdict"],"| aristas testables:",r["testable"])
    for row in r["rows"]: print(row)
    print("descriptivo VAR(1) (no entra en el veredicto):")
    for row in descriptive_p1(arrays,INFORMATIVE): print(row)
