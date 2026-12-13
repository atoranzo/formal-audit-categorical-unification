import sys, os, re, csv, glob
import numpy as np, mne
from scipy.signal import decimate
import analysis_qmin_v5 as V5
M = V5.M
ROI = [["F3","Fz","F4"],["C3","Cz","C4"],["P3","Pz","P4"],["O1","Oz","O2"]]
CH = [c for g in ROI for c in g]
PSG = os.path.expanduser("~/dream_data/sets/set16/psg")
SEED_E1 = 20261213

def load_state(f, cls):
    r = mne.io.read_raw_edf(f, preload=False, verbose="ERROR")
    fs = r.info["sfreq"]; assert fs == 2000.0
    if r.n_times < int(60*fs): return None
    d = r.get_data(start=r.n_times-int(60*fs))
    idx = [r.ch_names.index(c) for c in CH]
    roi = np.stack([d[idx[3*i:3*i+3]].mean(0) for i in range(4)])
    x = decimate(roi, 8, ftype="fir", zero_phase=True, axis=1)
    x = x[:, -15000:].reshape(4, 6, 2500).transpose(1, 2, 0)
    x = decimate(x, 10, ftype="fir", zero_phase=True, axis=1)
    if cls == "C1": x = decimate(x, 2, ftype="fir", zero_phase=True, axis=1)
    return x[:, M.TRIM:-M.TRIM, :]

def build(cls, limit=None):
    cal = {}; n = 0
    for f in sorted(glob.glob(PSG + "/*.edf")):
        b = os.path.basename(f)[:-4]; s = re.search(r"_(S\d+)_", b).group(1)
        X = load_state(f, cls)
        if X is not None:
            cal.setdefault(s, {})[b] = X; n += 1
        if limit and n >= limit: break
    return cal

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        for cls in ("C0", "C1"):
            c = build(cls, limit=2)
            print(cls, [(s, k, v.shape) for s, d in c.items() for k, v in d.items()])
        sys.exit(0)
    rng = np.random.default_rng(SEED_E1); out = {}
    grids = {a.split(":")[0]: tuple(int(x) for x in a.split(":")[1].split(",")) for a in sys.argv[1:]}
    for cls in [c for c in ("C0", "C1") if c in grids]:
        M.PMAX_GRID = grids[cls]
        cal = build(cls); path = "calibracion_etapa1_%s.csv" % cls
        print(cls, "estados:", sum(len(d) for d in cal.values()), "sujetos:", len(cal), flush=True)
        pmax, log = V5.calibrate5(cal, rng, path=path)
        out[cls] = (pmax, log[-1][1] if log else None)
        if pmax is not None:
            rows = [r for r in csv.DictReader(open(path)) if r["pmax"] == str(pmax)]
            subj = {}
            for r in rows:
                subj.setdefault(r["participante"], []).append(r["certificado"] == "1")
            print(cls, "tasa por sujeto:", {k: round(float(np.mean(v)), 2) for k, v in subj.items()})
    ok = {c: v for c, v in out.items() if v[0] is not None}
    if not ok: print("NO REALIZABLE para estos datos: C0 y C1 no superan CAL_MIN_RATE.")
    else:
        best = max(ok, key=lambda c: (ok[c][1], c == "C0"))
        print("PASA. Clase elegida:", best, "pmax:", ok[best][0], "tasa:", ok[best][1])
