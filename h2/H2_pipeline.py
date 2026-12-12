#!/usr/bin/env python3
"""
H2_pipeline.py  --  Analisis ejecutable de H2 para el Framework Q
=================================================================
Uso:
  python H2_pipeline.py --selftest              # valida el pipeline y la regla de decision con datos sinteticos
  python H2_pipeline.py --prereg                # escribe H2_prereg.md
  python H2_pipeline.py --npz epochs.npz        # datos reales (ver formato abajo)

Formato de epochs.npz (lo preparas tu a partir de ds005620 u otros datos):
  X       (n_epochs, n_canales, n_muestras)  EEG filtrado 1-40 Hz, referencia promedio, ya limpiado
  subject (n_epochs,)  id de sujeto
  y       (n_epochs,)  1 = experiencia consciente presente, 0 = ausente (definicion PREREGISTRADA)
  fs      escalar      frecuencia de muestreo
  group   (n_canales,) opcional: ROI (0..K-1) de cada canal; si falta, se reparten en K=6 bloques contiguos
"""
import argparse, json, sys
import numpy as np
from scipy.signal import welch, lfilter
from scipy.stats import wilcoxon
from sklearn.linear_model import LogisticRegression
from sklearn.preprocessing import StandardScaler
from sklearn.pipeline import make_pipeline
from sklearn.model_selection import GroupKFold
from sklearn.metrics import roc_auc_score

PREREG = """
# Preregistro H2 (Framework Q)  --  borrador para fijar ANTES de ver los datos

## Alcance
H2 no contrasta B1 ni ninguna correspondencia fenomenologica de Q. Contrasta si dos medidas EEG
(complejidad de Lempel-Ziv y correlacion total entre ROIs) llevan informacion distinta sobre la
presencia de experiencia reportada. Es la parte empirica de la separacion F / integracion demostrada en Lean.

## Hipotesis
- H2a (validez del pipeline). LZc normalizada es mayor en epocas con experiencia que sin ella.
  Replica la literatura de complejidad y estado de consciencia; si falla, el pipeline no es valido.
- H2b (aporte incremental de la integracion). Anadir TC_ROI a un modelo con LZc y covariables espectrales
  mejora la AUC out-of-fold (validacion por sujeto) para predecir experiencia.
- H2c (sensibilidad a la normalizacion). Se repite H2b con LZc_phase (normalizada por sustitutos de fases
  aleatorias, que destruyen tambien la estructura entre canales). Si el aporte de TC_ROI desaparece, el
  aporte de H2b depende de la normalizacion y no puede atribuirse a la integracion como tal.

## Medidas
LZc = LZ76 multicanal (binarizacion por mediana, escaneo temporal) / media de LZ de versiones barajadas.
LZc_phase = LZ / media de LZ de sustitutos con fases aleatorias (control espectral).
TC_ROI = suma H(ROI_i) - H(conjunta), ROIs binarizados por mediana, con correccion de Miller-Madow y
resta del valor con barajado temporal independiente por ROI.

## Reglas de decision (fijadas a priori)
- H2a apoyada: direccion LZc(exp) > LZc(no exp), Wilcoxon pareado por sujeto p<0.05 y dz>=0.5.
- H2b apoyada: IC95% bootstrap por sujeto de DeltaAUC con limite inferior > 0.
- H2b refutada (TC redundante): limite superior del IC95% de DeltaAUC < 0.02 (margen de equivalencia).
- En otro caso: no concluyente (se reporta el IC).

## Controles
- Validacion cruzada agrupada por sujeto (nunca epocas del mismo sujeto en train y test).
- Covariables espectrales (delta, alfa relativas) en el modelo base.
- Sustitutos de fases aleatorias y barajado para normalizar LZ; barajado temporal para sesgo de TC.
- Misma duracion de epoca y numero de canales/ROIs en todas las condiciones.
- Reportar tambien LZc_phase como analisis de sensibilidad.

## Limites declarados
- LZ y TC son medidas de senal/EEG, no del modelo generativo; no estiman D_KL[q||p] del agente.
- Un aporte incremental de TC puede deberse a que corrige confusion en LZ; no prueba que TC sea la medida de unidad.
- La definicion de y (experiencia presente) depende del reporte y debe fijarse antes del analisis.
"""

# ---------- LZ76 ----------
def lz76(s: bytes) -> int:
    n, i, c = len(s), 0, 0
    while i < n:
        l = 1
        while i + l <= n and s.find(s[i:i + l], 0, i + l - 1) != -1:
            l += 1
        c += 1
        i += l
    return c

def to_bytes(bits):
    return (bits.astype(np.uint8) + 48).tobytes()

def binarize_serialize(X):
    bits = (X > np.median(X, axis=1, keepdims=True))
    return bits.T.reshape(-1)

def phase_randomize(X, rng):
    F = np.fft.rfft(X, axis=1)
    ph = rng.uniform(0, 2 * np.pi, F.shape)
    ph[:, 0] = 0
    if X.shape[1] % 2 == 0:
        ph[:, -1] = 0
    return np.fft.irfft(np.abs(F) * np.exp(1j * ph), n=X.shape[1], axis=1)

def lz_features(X, rng, n_sur=2):
    raw = lz76(to_bytes(binarize_serialize(X)))
    shuf, phs = [], []
    for _ in range(n_sur):
        b = binarize_serialize(X).copy()
        rng.shuffle(b)
        shuf.append(lz76(to_bytes(b)))
        phs.append(lz76(to_bytes(binarize_serialize(phase_randomize(X, rng)))))
    return raw / np.mean(shuf), raw / np.mean(phs)

# ---------- TC entre ROIs (discreta, coherente con TC de QFEP.lean) ----------
def _H_mm(counts):
    p = counts[counts > 0] / counts.sum()
    return float(-(p * np.log(p)).sum() + (len(p) - 1) / (2 * counts.sum()))

def tc_roi(X, group, rng, n_shuf=3):
    K = int(group.max()) + 1
    roi = np.stack([X[group == k].mean(0) for k in range(K)])
    def tc(R):
        B = (R > np.median(R, axis=1, keepdims=True)).astype(int)
        codes = (B * (2 ** np.arange(K))[:, None]).sum(0)
        Hj = _H_mm(np.bincount(codes, minlength=2 ** K))
        Hm = sum(_H_mm(np.bincount(B[k], minlength=2)) for k in range(K))
        return Hm - Hj
    base = tc(roi)
    sh = []
    for _ in range(n_shuf):
        R = np.stack([rng.permutation(r) for r in roi])
        sh.append(tc(R))
    return base - float(np.mean(sh))

def spectral(X, fs):
    f, P = welch(X, fs=fs, nperseg=min(X.shape[1], 256), axis=1)
    tot = P[:, (f >= 1) & (f <= 40)].sum(1)
    d = P[:, (f >= 1) & (f < 4)].sum(1) / tot
    a = P[:, (f >= 8) & (f <= 12)].sum(1) / tot
    return float(d.mean()), float(a.mean())

def featurize(X, fs, group, seed=0):
    rng = np.random.default_rng(seed)
    rows = []
    for e in range(X.shape[0]):
        lz, lzp = lz_features(X[e], rng)
        d, a = spectral(X[e], fs)
        rows.append([lz, lzp, tc_roi(X[e], group, rng), d, a])
    return np.array(rows)  # LZc, LZc_phase, TC, delta, alpha

# ---------- estadistica ----------
def oof_auc_preds(F, y, subj, cols, k=5, seed=0):
    pred = np.zeros(len(y))
    gkf = GroupKFold(n_splits=min(k, len(np.unique(subj))))
    for tr, te in gkf.split(F, y, subj):
        m = make_pipeline(StandardScaler(), LogisticRegression(max_iter=1000))
        m.fit(F[tr][:, cols], y[tr])
        pred[te] = m.predict_proba(F[te][:, cols])[:, 1]
    return pred

def delta_auc_ci(p0, p1, y, subj, B=500, seed=0):
    rng = np.random.default_rng(seed)
    S = np.unique(subj)
    idx_by = {s: np.where(subj == s)[0] for s in S}
    d = []
    for _ in range(B):
        ss = rng.choice(S, len(S))
        ix = np.concatenate([idx_by[s] for s in ss])
        if len(np.unique(y[ix])) < 2:
            continue
        d.append(roc_auc_score(y[ix], p1[ix]) - roc_auc_score(y[ix], p0[ix]))
    return float(np.percentile(d, 2.5)), float(np.percentile(d, 97.5))

def analyze(F, y, subj, margin=0.02):
    out = {}
    S = np.unique(subj)
    m1 = np.array([F[(subj == s) & (y == 1), 0].mean() for s in S if ((subj == s) & (y == 1)).any() and ((subj == s) & (y == 0)).any()])
    m0 = np.array([F[(subj == s) & (y == 0), 0].mean() for s in S if ((subj == s) & (y == 1)).any() and ((subj == s) & (y == 0)).any()])
    diff = m1 - m0
    dz = float(diff.mean() / diff.std(ddof=1))
    p = float(wilcoxon(diff).pvalue) if len(diff) >= 6 else float('nan')
    out["H2a"] = dict(n_subj=len(diff), dz=dz, p_wilcoxon=p,
                      decision="apoyada" if (dz >= 0.5 and p < 0.05) else "no apoyada")
    base, full = [0, 3, 4], [0, 2, 3, 4]
    p0 = oof_auc_preds(F, y, subj, base)
    p1 = oof_auc_preds(F, y, subj, full)
    a0, a1 = roc_auc_score(y, p0), roc_auc_score(y, p1)
    lo, hi = delta_auc_ci(p0, p1, y, subj)
    dec = "apoyada" if lo > 0 else ("refutada (TC redundante)" if hi < margin else "no concluyente")
    out["H2b"] = dict(auc_base=float(a0), auc_con_TC=float(a1), dAUC=float(a1 - a0),
                      ci95=[lo, hi], margen=margin, decision=dec)
    # H2c: sensibilidad con LZc_phase en el modelo base
    p0c = oof_auc_preds(F, y, subj, [1, 3, 4])
    p1c = oof_auc_preds(F, y, subj, [1, 2, 3, 4])
    loc, hic = delta_auc_ci(p0c, p1c, y, subj)
    out["H2c_sens_phase"] = dict(dAUC=float(roc_auc_score(y, p1c) - roc_auc_score(y, p0c)), ci95=[loc, hic])
    return out

# ---------- datos sinteticos (solo para validar el pipeline) ----------
def synth(scenario, n_subj=10, n_ep=30, K=8, T=400, fs=250, seed=1):
    rng = np.random.default_rng(seed)
    X, y, subj = [], [], []
    for s in range(n_subj):
        off = rng.normal(0, 0.3)
        for _ in range(n_ep):
            r = np.clip(rng.uniform(0, 1) + off * 0.2, 0, 1)
            c = rng.uniform(0.0, 0.7) if scenario == "A" else 0.3
            z = 2.5 * (r - 0.5) + (2.5 * (c - 0.35) if scenario == "A" else 0.0)
            yy = int(rng.uniform() < 1 / (1 + np.exp(-3 * z)))
            phi = 0.97 * (1 - r)
            col = lfilter([1], [1, -phi], rng.standard_normal((K, T)), axis=1)
            sh = lfilter([1], [1, -phi], rng.standard_normal((1, T)), axis=1)
            X.append(np.sqrt(1 - c) * col + np.sqrt(c) * sh)
            y.append(yy); subj.append(s)
    return np.array(X), np.array(y), np.array(subj), fs

def default_group(n_ch, K=6):
    return np.minimum(np.arange(n_ch) * K // n_ch, K - 1)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--prereg", action="store_true")
    ap.add_argument("--npz")
    ap.add_argument("--out", default="H2_resultados.json")
    a = ap.parse_args()
    if a.prereg:
        open("H2_prereg.md", "w", encoding="utf-8").write(PREREG)
        print("escrito H2_prereg.md")
    if a.selftest:
        res = {}
        for sc in ["A", "B"]:
            X, y, subj, fs = synth(sc)
            F = featurize(X, fs, default_group(X.shape[1], 4))
            res[f"escenario_{sc}"] = analyze(F, y, subj)
        json.dump(res, open(a.out, "w"), indent=2)
        print(json.dumps(res, indent=2))
    if a.npz:
        d = np.load(a.npz, allow_pickle=True)
        X, y, subj, fs = d["X"], d["y"].astype(int), d["subject"], float(d["fs"])
        g = d["group"] if "group" in d.files else default_group(X.shape[1])
        F = featurize(X, fs, np.asarray(g))
        res = analyze(F, y, subj)
        json.dump(res, open(a.out, "w"), indent=2)
        print(json.dumps(res, indent=2))

if __name__ == "__main__":
    main()
