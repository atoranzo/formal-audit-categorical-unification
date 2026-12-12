"""Validacion del certificado de Q_min v4 con simulaciones (criterios fijados antes de ejecutar).
Uso: python validacion_qmin_v4.py [N_DATASETS] [NULL_REPS] [NE] [T] [NPROC]
Importa fit_var, select_order, certify de analysis_qmin_v4.py (mismo codigo que el analisis real).
Por defecto NE y T son supuestos: ajustalos a la forma real (n_epocas, n_puntos) de tus condiciones."""
import sys, csv, hashlib, numpy as np
from multiprocessing import Pool
import analysis_qmin_v4 as M

N=6; PMAX=4
CRIT=dict(size=(0.025,0.075), robust_max=0.10, power_min=0.80)
SCEN=["gauss","t3","garch","epoch","burst","violacion"]

def true_A(kind):
    r=0.9; w=2*np.pi*9/25
    A1=np.diag([2*r*np.cos(w)]*N); A2=np.diag([-r*r]*N)
    for i in range(N-1): A1[i+1,i]=0.10
    A=np.hstack([A1,A2])
    if kind=="violacion":
        A=np.hstack([A,np.zeros((N,N*3)),0.08*np.eye(N)  ])   # termino en retardo 6, fuera de PMAX
    return A

def gen(kind,ne,T,rng,burn=300):
    A=true_A(kind); p=A.shape[1]//N; tot=ne*T+burn
    if kind in("gauss","violacion","epoch","burst"): z=rng.standard_normal((tot,N))
    elif kind=="t3": z=rng.standard_t(3,(tot,N))/np.sqrt(3)
    elif kind=="garch":
        z=np.zeros((tot,N)); h=np.ones(N); g=rng.standard_normal((tot,N))
        for t in range(tot): z[t]=np.sqrt(h)*g[t]; h=0.1+0.2*z[t]**2+0.7*h
    if kind=="epoch":
        s=np.exp(0.6*rng.standard_normal(ne)); z[burn:]*=np.repeat(s,T)[:,None]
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
    nd=int(sys.argv[1]) if len(sys.argv)>1 else 200
    reps=int(sys.argv[2]) if len(sys.argv)>2 else 100
    ne=int(sys.argv[3]) if len(sys.argv)>3 else 40
    T=int(sys.argv[4]) if len(sys.argv)>4 else 246
    npr=int(sys.argv[5]) if len(sys.argv)>5 else 2
    jobs=[(k,1000*i+j,ne,T,reps) for i,k in enumerate(SCEN) for j in range(nd)]
    with Pool(npr) as pool: res=pool.map(one,jobs,chunksize=1)
    with open("validacion_qmin_v4_filas.csv","w",newline="") as f:
        w=csv.writer(f); w.writerow(["escenario","p","stat","umbral","cociente","certificado"]); w.writerows(res)
    print("escenario | n | rechazo (IC 95%) | cociente mediano | inestables | criterio")
    out={}
    for k in SCEN:
        r=[x for x in res if x[0]==k]; rej=np.mean([1-x[5] for x in r]); se=np.sqrt(rej*(1-rej)/len(r))
        out[k]=rej; qm=np.nanmedian([x[4] for x in r]) if any(x[4]==x[4] for x in r) else float("nan"); ni=sum(1 for x in r if x[2]!=x[2])
        crit={"gauss":"%.3f-%.3f"%CRIT["size"],"violacion":">=%.2f"%CRIT["power_min"]}.get(k,"<=%.2f"%CRIT["robust_max"])
        print("%-9s | %d | %.3f (%.3f-%.3f) | %.2f | %d | %s"%(k,len(r),rej,max(0,rej-1.96*se),rej+1.96*se,qm,ni,crit))
    ok=(CRIT["size"][0]<=out["gauss"]<=CRIT["size"][1] and out["violacion"]>=CRIT["power_min"]
        and all(out[k]<=CRIT["robust_max"] for k in("t3","garch","epoch","burst")))
    print("VEREDICTO:", "HERRAMIENTA VALIDADA" if ok else "NO VALIDADA (ver escenarios que fallan)")
