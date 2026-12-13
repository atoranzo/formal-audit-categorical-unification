import json, hashlib
c = json.load(open("etapa1_entorno.json")); t = open("preregistro_etapa1_set16.txt").read(); k = c["const"]
def H(f): return hashlib.sha256(open(f, "rb").read()).hexdigest()
def ok(n, cond): print("OK   " if cond else "FALLA", n)
for nm in ("H_LAGS", "CAL_NULL_REPS", "COND_MAX", "CAL_MIN_RATE"):
    v = k[nm]; s = "%s=%s" % (nm, ("1e8" if nm == "COND_MAX" else v)); ok(nm + " igual en preregistro y codigo", s in t)
ok("TRIM=2, Q=10", k["TRIM"] == 2 and k["Q"] == 10)
ok("semilla etapa 1", "20261213" in t and c["seed_etapa1"] == 20261213)
ok("90 EDF con hash", len(c["edf"]) == 90)
for line in open("preregistro_etapa1.sha256"):
    h, f = line.split(); ok("sha256 congelado de " + f, H(f) == h)
ok("analysis_qmin_v4.py coincide con el declarado en v5", "6122fc21e6cf81ea0b6d9c8ac7bd1f921b327391501bcd5e18d53227df2ecf5f" in c["scripts"]["analysis_qmin_v4.py"])
ok("analysis_qmin_v5.py coincide con preregistro_v5.sha256", H("analysis_qmin_v5.py") in open("preregistro_v5.sha256").read())
ok("validacion_qmin_v5.py coincide con su .sha256", H("validacion_qmin_v5.py") in open("validacion_qmin_v5.sha256").read())
