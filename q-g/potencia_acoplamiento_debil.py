#!/usr/bin/env python3
"""Power of the edge-detection step of the physical channel for the weak-coupling stratum.
Model: X_{t+1} = A X_t + eps_t, A = [[a, e],[e, a]], Cov(eps) = I, a = 0.5, n = 2 units.
Edge detected (kappa_hat = 1) if at least one of the two off-diagonal OLS coefficients is
significant at alpha/2 (Bonferroni over the two off-diagonal tests, alpha = 0.05).
Seeds: numpy default_rng(20261214 + s), s = 1..S. Output: CSV with Wilson 95% intervals. [N]
"""
import sys, numpy as np, pandas as pd
from scipy import stats

def detect(eps, T, R, rng, a=0.5, alpha=0.05):
    A = np.array([[a, eps], [eps, a]])
    X = np.zeros((R, T + 1, 2))
    X[:, 0, :] = rng.standard_normal((R, 2))
    e = rng.standard_normal((R, T, 2))
    for t in range(T):
        X[:, t + 1, :] = X[:, t, :] @ A.T + e[:, t, :]
    Z, Y = X[:, :-1, :], X[:, 1:, :]
    ZtZ = np.einsum('rti,rtj->rij', Z, Z)
    ZtY = np.einsum('rti,rtj->rij', Z, Y)
    inv = np.linalg.inv(ZtZ)
    B = inv @ ZtY
    s2 = ((Y - Z @ B) ** 2).sum(1) / (T - 2)
    p01 = 2 * stats.t.sf(np.abs(B[:, 0, 1] / np.sqrt(inv[:, 0, 0] * s2[:, 1])), T - 2)
    p10 = 2 * stats.t.sf(np.abs(B[:, 1, 0] / np.sqrt(inv[:, 1, 1] * s2[:, 0])), T - 2)
    thr = alpha / 2
    return ((p01 < thr) | (p10 < thr)).mean(), ((p01 < thr) & (p10 < thr)).mean()

def main(S=18, R=500, out='power_weak_coupling.csv'):
    eps_list, T_list, store = [0.0, 0.03, 0.05, 0.1, 0.3], [500, 2000, 8000], {}
    for s in range(1, S + 1):
        rng = np.random.default_rng(20261214 + s)
        for eps in eps_list:
            for T in T_list:
                store.setdefault((eps, T), []).append(detect(eps, T, R, rng))
    rows = []
    for (eps, T), v in sorted(store.items()):
        v = np.array(v); N = len(v) * R; k = int(round(v[:, 0].sum() * R))
        lo, hi = stats.binomtest(k, N).proportion_ci(method='wilson')
        rows.append(dict(eps=eps, T=T, seeds=len(v), reps=N, p_edge=k / N, ci_lo=lo, ci_hi=hi,
                         seed_min=v[:, 0].min(), seed_max=v[:, 0].max(), p_both=int(round(v[:, 1].sum() * R)) / N))
    pd.DataFrame(rows).to_csv(out, index=False)

if __name__ == '__main__':
    main(*(int(x) for x in sys.argv[1:3]))
