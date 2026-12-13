import sys, os, glob, json, hashlib, platform, subprocess
import numpy as np, scipy, mne
import analysis_qmin_v5 as V5
import etapa1_set16 as E
M = V5.M
def h(p): return hashlib.sha256(open(p, "rb").read()).hexdigest()
for cls, T in (("C0", 246), ("C1", 121)):
    cal = E.build(cls); n = sum(len(d) for d in cal.values())
    assert n == 90 and len(cal) == 10, (cls, n, len(cal))
    for d in cal.values():
        for X in d.values(): assert X.shape == (6, T, 4) and np.isfinite(X).all()
    print(cls, "OK", n, "estados", len(cal), "sujetos")
cfg = dict(python=sys.version, platform=platform.platform(), numpy=np.__version__, scipy=scipy.__version__, mne=mne.__version__,
    const={k: getattr(M, k) for k in ("EPS_MIN","NULL_REPS","CAL_NULL_REPS","BOOT_REPS","MIN_TESTABLE","COND_MAX","Q","TRIM","SEED","H_LAGS","PMAX_GRID","CAL_MIN_RATE")},
    seed_etapa1=E.SEED_E1, commit=subprocess.check_output(["git","rev-parse","HEAD"]).decode().strip(),
    scripts={f: h(f) for f in ["analysis_qmin_v4.py","analysis_qmin_v5.py","etapa1_set16.py","etapa1_validacion.py","preregistro_etapa1_set16.txt"]},
    edf={os.path.basename(f): h(f) for f in sorted(glob.glob(E.PSG + "/*.edf"))})
json.dump(cfg, open("etapa1_entorno.json", "w"), indent=1, default=str)
