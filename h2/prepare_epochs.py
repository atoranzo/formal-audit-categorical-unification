import pathlib, zipfile, tempfile, os, json
from math import gcd
import numpy as np, pandas as pd
from scipy.signal import resample_poly, butter, sosfiltfilt
H = pathlib.Path.home(); B = H / "dream_data"
exec((B / "blind_qc.py").read_text().split("rows = []")[0])
ns = {}; exec("\n".join((H / "c2_ds005620.py").read_text().splitlines()[:131]), ns)
ns["SLICES"] = [(0, 3), (3, 6), (6, 9), (9, 12)]
cfg = dict(ns["CFG"], thr_bad=3, min_good_region=2)
mp13 = {k.upper(): norm(v) for k, v in json.load(open(B / "set13_map.json")).items()}
CH = [mp13[t] for t in TARGET]
dr = pd.read_csv(B / "dream_db" / "Data records.csv", encoding="utf-8-sig")
dr = dr[dr["Amendment"] == dr.groupby("Set ID")["Amendment"].transform("max")].drop_duplicates("Filename")
dr = dr[dr["Set ID"] == 13].copy()
dr["key"] = dr["Filename"].astype(str).str.replace("\\", "/").str.split("/").str[-1].str.lower()
if not dr["key"].str.endswith(".edf").any(): dr["key"] = dr["key"] + ".edf"
dr["lab"] = dr["Experience"].map({"No experience": 0, "Experience": 1, "Without recall": 2})
dr["stage"] = dr["Last sleep stage"].replace({"N3/NREM3/NREM4": "N3"})
sel = dr[dr["lab"].notna() & (dr["stage"] == "N2")].reset_index(drop=True)
zf = zipfile.ZipFile(next((B / "sets" / "set13").glob("*.zip")))
idx = {os.path.basename(n).lower(): n for n in zf.namelist() if n.lower().endswith(".edf")}
sos = butter(4, [0.5, 40], btype="bandpass", fs=250, output="sos")
sq = butter(4, [1, 40], btype="band", fs=250, output="sos")
Xs, subj, lab, fil = [], [], [], []
sel = sel[sel["key"].isin(idx)]
for j, (_, r) in enumerate(sel.iterrows()):
    with tempfile.TemporaryDirectory() as td:
        p = zf.extract(idx[r["key"]], td)
        try: sig, dur = parse(p)
        except Exception: continue
    if any(c not in sig for c in CH): continue
    fs = sig[CH[4]][1]; X = np.vstack([sig[c][0] for c in CH])
    W = X[:, -int(60 * fs):]
    skq = butter(4, [1, 40], btype="band", fs=fs, output="sos")
    Y = np.vstack([sosfiltfilt(skq, x) if x.std() > 0 else x for x in W])
    if (Y.std(axis=1) > 150).any(): continue
    X = X[:, -int(75 * fs):]; X = X - X.mean(axis=0, keepdims=True)
    fsr = int(round(fs)); g = gcd(250, fsr)
    X = resample_poly(X, 250 // g, fsr // g, axis=1)
    X = sosfiltfilt(sos, X, axis=1)
    if X.shape[1] < 15000: continue
    reg, n_tot, n_ok = ns["epochs_regional"](X[:, -15000:], cfg)
    if n_ok < 5: continue
    for e in reg:
        Xs.append(e.astype(np.float32)); subj.append(int(r["Subject ID"])); lab.append(int(r["lab"])); fil.append(r["key"])
    if j % 25 == 0: print(j, len(Xs), flush=True)
X = np.stack(Xs); subj = np.array(subj); lab = np.array(lab); fil = np.array(fil)
m = lab < 2
np.savez_compressed("epochs.npz", X=X[m], subject=subj[m], y=lab[m], fs=250, awakening=fil[m])
y2 = (lab >= 1).astype(int)
np.savez_compressed("epochs_sens_CEWR.npz", X=X, subject=subj, y=y2, fs=250, awakening=fil)
print("CE/NE:", m.sum(), "epocas,", len(set(fil[m])), "despertares,", len(set(subj[m])), "sujetos; E:", int(lab[m].sum()), "NE:", int((lab[m] == 0).sum()))
print("con CEWR:", len(lab), "epocas,", len(set(fil)), "despertares")
