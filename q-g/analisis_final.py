#!/usr/bin/env python3
"""Analisis final de la prediccion de Q_spec: kappa desde señales (VAR(1)) frente a kappa_hat desde R_cm.

Uso:
  python3 analisis_final.py --selftest
  python3 analisis_final.py --datos datos.npz --p0 0.70 --min-informativos 16 --umbral-kappa 0.60

datos.npz: X (S,T,n) señales; cm (S,n,n) aciertos de cross-matching por par; ntr (ensayos por par);
           ctrl (S,) acierto de control en pares de la misma via.
Los umbrales deben fijarse y registrarse (hash) ANTES de abrir datos reales.
"""
import argparse, itertools, json, hashlib, sys
import numpy as np
from scipy.stats import norm
from scipy.sparse.csgraph import connected_components

ALPHA = 0.05

def n_components(adj):
    return connected_components(adj.astype(int), directed=False)[0]

def kappa_signal(X, alpha=ALPHA):
    T, n = X.shape
    X0, X1 = X[:-1], X[1:]
    C0 = X0.T @ X0 / (T - 1)
    A = (X1.T @ X0 / (T - 1)) @ np.linalg.inv(C0)
    res = X1 - X0 @ A.T
    s2 = res.var(axis=0, ddof=n)
    Cinv = np.linalg.inv(C0)
    se = np.sqrt(np.outer(s2, np.diag(Cinv)) / (T - 1))
    z = np.abs(A / se)
    zc = norm.isf(alpha / (2 * n * (n - 1)))
    sig = z > zc
    adj = np.triu(sig | sig.T, 1)
    adj = adj | adj.T
    return n_components(adj), A

def kappa_behav(cm, ntr, ctrl, alpha=ALPHA):
    n = cm.shape[0]
    pairs = list(itertools.combinations(range(n), 2))
    z = norm.isf(alpha / len(pairs))
    tau = min(max(0.5 + (ctrl - 0.5) / 2, 0.5), 0.99)
    adj = np.zeros((n, n), bool)
    for i, j in pairs:
        acc = cm[i, j] / ntr
        if (acc - tau) / np.sqrt(tau * (1 - tau) / ntr) > z:
            adj[i, j] = adj[j, i] = True
    return n_components(adj)

def cohen_kappa(a, b):
    a, b = np.asarray(a), np.asarray(b)
    cats = np.unique(np.concatenate([a, b]))
    po = np.mean(a == b)
    pe = sum(np.mean(a == c) * np.mean(b == c) for c in cats)
    return 1.0 if pe == 1 else (po - pe) / (1 - pe)

def clopper_pearson_low(k, n, alpha=ALPHA):
    from scipy.stats import beta
    return 0.0 if k == 0 else beta.ppf(alpha, k, n - k + 1)

def analizar(X, cm, ntr, ctrl, p0, umbral_kappa, min_inf):
    from scipy.stats import binom
    ks = np.array([kappa_signal(x)[0] for x in X])
    kb = np.array([kappa_behav(c, ntr, k) for c, k in zip(cm, ctrl)])
    inf = (ks > 1) | (kb > 1)
    n_inf = int(inf.sum())
    k_inf = int(((ks == kb) & inf).sum())
    pval = float(binom.sf(k_inf - 1, n_inf, p0)) if n_inf > 0 else 1.0
    primario = bool(n_inf >= min_inf and pval <= ALPHA)
    ck = cohen_kappa(ks, kb)
    return dict(n=len(ks), n_informativos=n_inf, acuerdos_informativos=k_inf,
                p_exacto_H0_acuerdo_menor_igual_p0=pval, cumple_primario=primario,
                informativo=bool(n_inf >= min_inf),
                acuerdo_global=float(np.mean(ks == kb)), cohen_kappa_secundario=float(ck),
                cohen_kappa_cumple=bool(ck >= umbral_kappa),
                tabla={f"{int(a)}->{int(b)}": int(np.sum((ks == a) & (kb == b)))
                       for a in np.unique(ks) for b in np.unique(kb)})

def simular(S, n=6, T=2000, ntr=160, p_hi=0.85, fuga=0.05, puente=True, seed=0):
    rng = np.random.default_rng(seed)
    Xs, cms, ctrls, ktrue = [], [], [], []
    for _ in range(S):
        k = rng.choice([1, 2, 3], p=[0.4, 0.3, 0.3])
        g = np.repeat(np.arange(k), np.ceil(n / k).astype(int))[:n]
        g = np.sort(g)
        A = np.zeros((n, n))
        for c in np.unique(g):
            idx = np.where(g == c)[0]
            for a, b in zip(idx[:-1], idx[1:]):
                A[a, b] = A[b, a] = 0.30
        A += 0.2 * np.eye(n)
        A *= 0.9 / max(0.9, np.max(np.abs(np.linalg.eigvals(A))))
        X = np.zeros((T, n))
        for t in range(1, T):
            X[t] = A @ X[t - 1] + rng.standard_normal(n)
        kb_true = k if puente else rng.choice([1, 2, 3])
        gb = np.sort(np.repeat(np.arange(kb_true), np.ceil(n / kb_true).astype(int))[:n])
        same = gb[:, None] == gb[None, :]
        p = np.where(same, p_hi, 0.5 + fuga)
        cm = rng.binomial(ntr, p)
        cm = np.triu(cm, 1); cm = cm + cm.T
        Xs.append(X); cms.append(cm); ctrls.append(rng.binomial(ntr, p_hi) / ntr); ktrue.append(k)
    return np.array(Xs), np.array(cms), ntr, np.array(ctrls), np.array(ktrue)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--datos")
    ap.add_argument("--p0", type=float)
    ap.add_argument("--min-informativos", type=int)
    ap.add_argument("--umbral-kappa", type=float)
    a = ap.parse_args()
    if a.selftest:
        out = {}
        for nombre, puente in (("puente_verdadero", True), ("puente_falso", False)):
            X, cm, ntr, ctrl, kt = simular(60, puente=puente, seed=7)
            out[nombre] = analizar(X, cm, ntr, ctrl, 0.70, 0.60, 16)
        print(json.dumps(out, indent=1))
        return
    if a.datos is None or a.p0 is None or a.min_informativos is None or a.umbral_kappa is None:
        sys.exit("Faltan --datos, --p0, --min-informativos y --umbral-kappa (fijados y registrados antes de abrir datos).")
    d = np.load(a.datos)
    h = hashlib.sha256(open(a.datos, "rb").read()).hexdigest()
    res = analizar(d["X"], d["cm"], int(d["ntr"]), d["ctrl"], a.p0, a.umbral_kappa, a.min_informativos)
    res["sha256_datos"] = h
    print(json.dumps(res, indent=1))

if __name__ == "__main__":
    main()
