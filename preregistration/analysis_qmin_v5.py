"""Analisis Q_min segun preregistro v5. Ejecutar UNA vez: python analysis_qmin_v5.py <sedation-restingstate.zip>
Identico a analysis_qmin_v4.py (se importa y se verifica su hash) salvo tres cambios declarados:
 (1) el ajuste VAR usado por el certificado y por J es FGLS: pesos 1/sigma_t por canal y retardo-ecuacion, sigma_t = RMS local (ventana 31, dentro de cada epoca) de los residuos OLS;
     el estadistico de blancura se calcula sobre residuos estandarizados por sigma_t;
 (2) la seleccion del orden p (BIC) sigue usando el ajuste OLS de v4;
 (3) la calibracion registra estadistico, umbral y cociente por estado (calibracion_qmin_v5.csv)."""
import sys, csv, hashlib, numpy as np
from scipy.ndimage import uniform_filter1d
import analysis_qmin_v4 as M

V4_SHA="6122fc21e6cf81ea0b6d9c8ac7bd1f921b327391501bcd5e18d53227df2ecf5f"
W=31
assert hashlib.sha256(open(M.__file__,"rb").read()).hexdigest()==V4_SHA, "analysis_qmin_v4.py no coincide con la version preregistrada"

_orig_fit=M.fit_var; _orig_select=M.select_order
def fit_fgls(X,p,s=None):
    A0,E0,P0,R0=_orig_fit(X,p,s)
    ne,T,n=X.shape; s=p if s is None else s
    mu=X.reshape(-1,n).mean(0); Xc=X-mu
    Y=Xc[:,s:].reshape(-1,n)
    Z=np.concatenate([Xc[:,s-k:T-k] for k in range(1,p+1)],axis=2).reshape(-1,n*p)
    sig=np.sqrt(uniform_filter1d(R0**2,size=W,axis=1,mode="nearest")+1e-12).reshape(-1,n)
    A=np.empty((n,n*p))
    for i in range(n):
        w=1.0/sig[:,i]; A[i]=np.linalg.lstsq(Z*w[:,None],Y[:,i]*w,rcond=None)[0]
    Rraw=Y-Z@A.T
    return A,np.cov(Rraw.T),np.cov(Z.T),(Rraw/sig).reshape(ne,T-s,n)
def select_ols(X,pmax):
    M.fit_var=_orig_fit
    try: return _orig_select(X,pmax)
    finally: M.fit_var=fit_fgls
M.fit_var=fit_fgls; M.select_order=select_ols

def calibrate5(cal,rng,path="calibracion_qmin_v5.csv"):
    rows=[]; log=[]
    for pmax in M.PMAX_GRID:
        oks=[]
        for p_,lv_ in ((p,l) for p in cal for l in cal[p]):
            X=cal[p_][lv_]
            if M.too_ill(X): oks.append(False); rows.append((pmax,p_,lv_,None,"mal_condicionado",None,None,None)); continue
            po=M.select_order(X,pmax); c=M.certify(X,po,rng,M.CAL_NULL_REPS); oks.append(bool(c["ok"]))
            if "stat" in c: rows.append((pmax,p_,lv_,po,int(c["ok"]),c["stat"],c["thr"],c["stat"]/c["thr"]))
            else: rows.append((pmax,p_,lv_,po,"inestable",None,None,None))
        rate=float(np.mean(oks)); log.append((pmax,rate,len(oks)))
        print("calibracion pmax=%d: %.3f certificadas de %d"%(pmax,rate,len(oks)),flush=True)
        with open(path,"w",newline="") as f:
            w=csv.writer(f); w.writerow(["pmax","participante","nivel","p","certificado","stat","umbral","cociente"]); w.writerows(rows)
        if rate>=M.CAL_MIN_RATE: return pmax,log
    return None,log

if __name__=="__main__":
    rng=np.random.default_rng(M.SEED)
    cal_spec={p:[(1,2),(3,4)] for p in M.CALIBRATION}
    cal=M.load_real(sys.argv[1],cal_spec)
    pmax,log=calibrate5(cal,rng); del cal
    if pmax is None:
        print("NO REALIZABLE: ningun pmax de",M.PMAX_GRID,"certifica >=",M.CAL_MIN_RATE,"de la calibracion. No se abren senales informativas."); sys.exit(0)
    print("pmax elegido:",pmax,flush=True)
    arrays=M.load_real(sys.argv[1],M.INFORMATIVE)
    r=M.run(arrays,M.INFORMATIVE,rng,pmax); print(r["verdict"],"| aristas testables:",r["testable"])
    for row in r["rows"]: print(row)
    print("descriptivo VAR(1) (no entra en el veredicto):")
    for row in M.descriptive_p1(arrays,M.INFORMATIVE): print(row)
