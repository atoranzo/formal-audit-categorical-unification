import QAuditAnalytic.QGSpec

namespace QAudit

/-- Teorema principal de Q_spec en Q_G (n = 3 para los contraejemplos). -/
theorem Qspec_main :
    (∀ x y : GSys 3, x.PhiSpec = y.PhiSpec → x.psiK = y.psiK) ∧
    (∀ x y : GSys 3, x.PhiSpec < y.PhiSpec → x.psiK ≤ y.psiK) ∧
    (∀ x y : GSys 3, x.Iso y → x.PhiSpec = y.PhiSpec) ∧
    (∀ x y : GSys 3, x.P = y.P → x.lagCov = y.lagCov → x.PhiSpec = y.PhiSpec) ∧
    (∃ x y : GSys 3, x.psiK ≠ y.psiK) ∧
    (∃ x y : GSys 3, x.J = y.J ∧ x.kappa ≠ y.kappa) :=
  ⟨(GSys.A9U (by norm_num)).1, (GSys.A9U (by norm_num)).2,
    fun _ _ h => GSys.PhiSpec_respects_iso h,
    fun _ _ hP hL => GSys.PhiSpec_of_obs hP hL,
    psiK_nonconstant, J_not_determines_kappa⟩

#print axioms Qspec_main

end QAudit
