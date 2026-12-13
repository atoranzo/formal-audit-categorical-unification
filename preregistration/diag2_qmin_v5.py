"""Exploratorio: cociente estadistico/umbral del certificado con OLS vs FGLS, mismos estados de calibracion, misma semilla."""
import sys, numpy as np
import analysis_qmin_v5 as A5
M=A5.M
def run(X,p,fit,seed):
    M.fit_var=fit
    c=M.certify(X,p,np.random.default_rng(seed),M.CAL_NULL_REPS)
    return c.get("stat",float("nan")),c.get("thr",float("nan")),c.get("reason","")
if __name__=="__main__":
    ps=[1,3,7]
    cal=M.load_real(sys.argv[1],{p:[(1,2)] for p in ps})
    for p in ps:
        for lv in (1,2):
            X=cal[p][lv]
            for pp in (6,12):
                for name,fit in (("OLS",A5._orig_fit),("FGLS",A5.fit_fgls)):
                    s,t,r=run(X,pp,fit,12345)
                    print("part %d nivel %d p=%2d %-4s stat %9.1f umbral %9.1f cociente %5.2f %s"%(p,lv,pp,name,s,t,s/t,r),flush=True)
    M.fit_var=A5.fit_fgls
