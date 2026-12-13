import numpy as np, itertools, pandas as pd
from scipy.stats import norm
rng=np.random.default_rng(20261213)
N=6; pairs=list(itertools.combinations(range(N),2)); P=len(pairs)
idx=np.array(pairs)
alpha=0.05; z=norm.isf(alpha/P)
def groups(k):
    sizes={1:[6],2:[3,3],3:[2,2,2]}[k]
    return np.repeat(np.arange(len(sizes)),sizes)
def kappa_hat(sig):
    R=sig.shape[0]
    M=np.zeros((R,N,N),bool); M[:,idx[:,0],idx[:,1]]=sig; M[:,idx[:,1],idx[:,0]]=sig
    M|=np.eye(N,dtype=bool)
    for _ in range(3): M=(M.astype(np.int8)@M.astype(np.int8))>0
    first=np.ones((R,N),bool)
    for i in range(N):
        for j in range(i): first[:,i]&=~M[:,i,j]
    return first.sum(1)
rows=[]; R=2000
for k,p_hi,T,d in itertools.product([1,2,3],[0.65,0.75,0.85],[20,40,80,160],[0.0,0.05,0.10]):
    g=groups(k); same=(g[idx[:,0]]==g[idx[:,1]])
    p=np.where(same,p_hi,0.5+d)
    cnt=rng.binomial(T,p,size=(R,P)); acc=cnt/T
    ctrl=rng.binomial(T,p_hi,size=(R,1))/T
    tau=np.clip(0.5+(ctrl-0.5)/2,0.5,0.99)
    s1=(acc-0.5)/np.sqrt(0.25/T)>z
    s2=(acc-tau)/np.sqrt(tau*(1-tau)/T)>z
    for name,s in (('E1_vs_azar',s1),('E2_vs_punto_medio',s2)):
        kh=kappa_hat(s)
        rows.append(dict(kappa=k,p_hi=p_hi,T=T,fuga=d,est=name,acierto_kappa=(kh==k).mean(),err_psi=np.abs(1/kh-1/k).mean()))
df=pd.DataFrame(rows); df.to_csv('validacion_canal_sintetica.csv',index=False)
m=df.groupby(['est','p_hi','fuga','T']).acierto_kappa.min().reset_index()
print(m[m.acierto_kappa>=0.9].to_string(index=False)); print(len(m[m.acierto_kappa>=0.9]),'de',len(m))
