"""Diagnostico EXPLORATORIO (no es un test ni entra en ningun veredicto) de por que el certificado v5 rechaza la calibracion real.
Uso: python3 diag_qmin_v5.py <sedation-restingstate.zip> [participantes separados por coma, por defecto 1,3,7]"""
import sys, numpy as np
from scipy.stats import kurtosis
import analysis_qmin_v5 as A5
M=A5.M

def perlag(R,H=10):
    n=R.shape[2]; S0=np.cov(R.reshape(-1,n).T); Li=np.linalg.inv(np.linalg.cholesky(S0)); out=[]
    for h in range(1,H+1):
        a=R[:,h:].reshape(-1,n); b=R[:,:-h].reshape(-1,n); N=len(a)
        Mx=Li@(a.T@b/N)@Li.T; out.append(N*np.sum(Mx**2)/(n*n))
    return np.array(out)

def diag(X,label):
    ne,T,n=X.shape
    Xc=X-X.reshape(-1,n).mean(0)
    f=np.fft.rfftfreq(T,d=1/25); P=(np.abs(np.fft.rfft(Xc*np.hanning(T)[None,:,None],axis=1))**2).mean(axis=(0,2))
    hi=P[f>10].sum()/P.sum(); lo=P[f<2].sum()/P.sum()
    print("%s | forma %s | cond %.1e | potencia >10Hz %.4f | <2Hz %.3f"%(label,X.shape,np.linalg.cond(np.cov(Xc.reshape(-1,n).T)),hi,lo))
    for p in (4,12):
        A,E,P_,Rf=A5.fit_fgls(X,p); R0=A5._orig_fit(X,p)[3]
        ev=np.log(R0.var(axis=1).mean(axis=1)); ac=[np.mean([np.corrcoef(R0[:,1:,c].ravel(),R0[:,:-1,c].ravel())[0,1] for c in range(n)])]
        print("  p=%2d | contribucion por retardo (1.0 = esperado bajo blancura, FGLS): %s"%(p,np.round(perlag(Rf),2)))
        print("         OLS por retardo: %s"%np.round(perlag(R0),2))
        print("         kurtosis exceso residual %.2f | sd log-varianza entre epocas %.2f | autocorr lag1 media %.3f"%(kurtosis(R0.reshape(-1,n),axis=0).mean(),ev.std(),ac[0]))

if __name__=="__main__":
    ps=[int(x) for x in sys.argv[2].split(",")] if len(sys.argv)>2 else [1,3,7]
    cal=M.load_real(sys.argv[1],{p:[(1,2)] for p in ps})
    for p in ps:
        for lv in (1,2): diag(cal[p][lv],"participante %d nivel %d"%(p,lv))
