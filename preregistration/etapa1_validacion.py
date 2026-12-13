"""Validacion v5 del certificado Q_min: estadistico de blancura robusto a varianza no estacionaria.
Uso: QSTAT=<orig|fgls31> python validacion_qmin_v5.py [N_DATASETS] [NULL_REPS] [NE] [T] [NPROC] [SEED0]
El umbral se sigue calibrando con el mismo estadistico bajo nulo gaussiano homocedastico (certify de analysis_qmin_v4),
asi que el tamano gaussiano es correcto por construccion; la robustez se mide empiricamente.
Criterios (fijados antes de ejecutar): tamano gauss 2.5-7.5%; robustez (t3, garch, epoch0.6, burst) <=10%;
potencia (violacion, viol_epoch) >=80%. Las filas epoch0.1..0.4 son solo curva dosis-respuesta."""
import os, sys, csv, numpy as np
from multiprocessing import Pool
from scipy.ndimage import uniform_filter1d
import analysis_qmin_v4 as M

N=4; PMAX=int(os.environ.get("PMAX","4")); QSTAT=os.environ.get("QSTAT","fgls31")
CRIT=dict(size=(0.025,0.075), robust_max=0.10, power_min=0.80)
SCEN=["gauss","t3","garch","epoch0.6","burst","violacion","viol_epoch","epoch0.1","epoch0.2","epoch0.4"]
ROBUST=("t3","garch","epoch0.6","burst"); POWER=("violacion","viol_epoch")

_orig_fit=M.fit_var
def fit_fgls(X,p,s=None):
    A0,E0,P0,R0=_orig_fit(X,p,s)
    if QSTAT=="orig": return A0,E0,P0,R0
    ne,T,n=X.shape; s=p if s is None else s; W=int(QSTAT.replace("fgls",""))
    mu=X.reshape(-1,n).mean(0); Xc=X-mu
    Y=Xc[:,s:].reshape(-1,n)
    Z=np.concatenate([Xc[:,s-k:T-k] for k in range(1,p+1)],axis=2).reshape(-1,n*p)
    sig=np.sqrt(uniform_filter1d(R0**2,size=W,axis=1,mode="nearest")+1e-12).reshape(-1,n)
    A=np.empty((n,n*p))
    for i in range(n):
        w=1.0/sig[:,i]; A[i]=np.linalg.lstsq(Z*w[:,None],Y[:,i]*w,rcond=None)[0]
    R=(Y-Z@A.T)/sig
    return A,np.cov(R.T),np.cov(Z.T),R.reshape(ne,T-s,n)
M.fit_var=fit_fgls
_orig_select=M.select_order
def select_ols(X,pmax):
    M.fit_var=_orig_fit
    try: return _orig_select(X,pmax)
    finally: M.fit_var=fit_fgls
M.select_order=select_ols

def true_A(viol):
    r=0.9; w=2*np.pi*9/25
    A1=np.diag([2*r*np.cos(w)]*N); A2=np.diag([-r*r]*N)
    for i in range(N-1): A1[i+1,i]=0.10
    A=np.hstack([A1,A2])
    if viol: A=np.hstack([A,np.zeros((N,N*3)),0.08*np.eye(N)])
    return A

def gen(kind,ne,T,rng,burn=300):
    viol=kind.startswith("viol"); A=true_A(viol); p=A.shape[1]//N; tot=ne*T+burn
    if kind=="t3": z=rng.standard_t(3,(tot,N))/np.sqrt(3)
    elif kind=="garch":
        z=np.zeros((tot,N)); h=np.ones(N); g=rng.standard_normal((tot,N))
        for t in range(tot): z[t]=np.sqrt(h)*g[t]; h=0.1+0.2*z[t]**2+0.7*h
    else: z=rng.standard_normal((tot,N))
    if kind.startswith("epoch") or kind=="viol_epoch":
        sd=0.6 if kind=="viol_epoch" else float(kind[5:])
        s=np.exp(sd*rng.standard_normal(ne)); z[burn:]*=np.repeat(s,T)[:,None]
    if kind=="burst":
        env=np.exp(0.5*np.convolve(rng.standard_normal(tot),np.ones(50)/np.sqrt(50),"same")); z*=env[:,None]
    x=np.zeros((tot,N))
    for t in range(p,tot): x[t]=sum(A[:,i*N:(i+1)*N]@x[t-1-i] for i in range(p))+z[t]
    return x[burn:].reshape(ne,T,N)

def one(args):
    kind,seed,ne,T,reps=args
    rng=np.random.default_rng(seed); X=gen(kind,ne,T,rng)
    p=M.select_order(X,PMAX); c=M.certify(X,p,rng,reps)
    if "stat" not in c: return (kind,p,np.nan,np.nan,np.nan,0)
    return (kind,p,c["stat"],c["thr"],c["stat"]/c["thr"],int(c["ok"]))

if __name__=="__main__":
    a=sys.argv[1:]; g=lambda i,d: int(a[i]) if len(a)>i else d
    nd,reps,ne,T,npr,s0=g(0,200),g(1,100),g(2,39),g(3,246),g(4,2),g(5,50000)
    jobs=[(k,s0+1000*i+j,ne,T,reps) for i,k in enumerate(SCEN) for j in range(nd)]
    with Pool(npr) as pool: res=pool.map(one,jobs,chunksize=1)
    with open("validacion_qmin_v5_%s_filas.csv"%QSTAT,"w",newline="") as f:
        w=csv.writer(f); w.writerow(["escenario","p","stat","umbral","cociente","certificado"]); w.writerows(res)
    print("QSTAT =",QSTAT); print("escenario | n | rechazo (IC 95%) | cociente mediano | criterio"); out={}
    for k in SCEN:
        r=[x for x in res if x[0]==k]; rej=np.mean([1-x[5] for x in r]); se=np.sqrt(rej*(1-rej)/len(r)); out[k]=rej
        qm=np.nanmedian([x[4] for x in r]) if any(x[4]==x[4] for x in r) else float("nan")
        crit="%.3f-%.3f"%CRIT["size"] if k=="gauss" else (">=%.2f"%CRIT["power_min"] if k in POWER else ("<=%.2f"%CRIT["robust_max"] if k in ROBUST else "(dosis-respuesta)"))
        print("%-10s | %d | %.3f (%.3f-%.3f) | %.2f | %s"%(k,len(r),rej,max(0,rej-1.96*se),rej+1.96*se,qm,crit))
    ok=(CRIT["size"][0]<=out["gauss"]<=CRIT["size"][1] and all(out[k]>=CRIT["power_min"] for k in POWER) and all(out[k]<=CRIT["robust_max"] for k in ROBUST))
    print("VEREDICTO:","HERRAMIENTA VALIDADA" if ok else "NO VALIDADA (ver escenarios que fallan)")
