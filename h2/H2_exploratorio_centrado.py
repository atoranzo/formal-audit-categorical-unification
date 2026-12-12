import json, os, numpy as np
from sklearn.metrics import roc_auc_score
from H2_pipeline import featurize, oof_auc_preds, delta_auc_ci

d = np.load("epochs.npz", allow_pickle=True)
X, y, subj, fs = d["X"], d["y"].astype(int), d["subject"], float(d["fs"])
g = np.asarray(d["group"])
if os.path.exists("H2_features_real.npy"):
    F = np.load("H2_features_real.npy")
else:
    F = featurize(X, fs, g); np.save("H2_features_real.npy", F)
names = ["LZc", "LZc_phase", "TC", "delta", "alpha"]
S = np.unique(subj)

def eta2(v):
    ssb = sum((subj == s).sum() * (v[subj == s].mean() - v.mean()) ** 2 for s in S)
    return float(ssb / ((v - v.mean()) ** 2).sum())

def center(F, scale):
    G = F.copy()
    for s in S:
        i = subj == s
        sd = F[i].std(0) + 1e-12
        G[i] = F[i] - F[i].mean(0)
        if scale: G[i] = G[i] / sd
    return G

def evaluate(G):
    out = {}
    for tag, b, f in [("primario", [0, 3, 4], [0, 2, 3, 4]), ("phase", [1, 3, 4], [1, 2, 3, 4])]:
        p0 = oof_auc_preds(G, y, subj, b); p1 = oof_auc_preds(G, y, subj, f)
        lo, hi = delta_auc_ci(p0, p1, y, subj)
        a0, a1 = roc_auc_score(y, p0), roc_auc_score(y, p1)
        out[tag] = dict(auc_base=float(a0), auc_con_TC=float(a1), dAUC=float(a1 - a0), ci95=[lo, hi])
    out["auc_univariado"] = {names[c]: float(roc_auc_score(y, oof_auc_preds(G, y, subj, [c]))) for c in range(5)}
    return out

res = {"etiqueta": "EXPLORATORIO, no preregistrado. El centrado usa otras epocas del mismo sujeto (sin etiquetas).",
       "eta2_entre_sujetos": {names[c]: eta2(F[:, c]) for c in range(5)},
       "sin_centrar": evaluate(F),
       "centrado": evaluate(center(F, False)),
       "centrado_y_escalado": evaluate(center(F, True))}
json.dump(res, open("H2_exploratorio_centrado.json", "w"), indent=2)
print(json.dumps(res, indent=2))
