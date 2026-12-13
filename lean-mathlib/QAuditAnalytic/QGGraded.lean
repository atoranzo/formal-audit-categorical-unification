import QAuditAnalytic.QGCoexp

open Matrix

namespace QAudit

variable {n : ℕ}

/-- D11: grado graduado `u_g = 1 - exp (-2 J)`, estrictamente creciente en `J`. -/
noncomputable def GSys.ug (x : GSys n) : ℝ := 1 - Real.exp (-2 * x.J)

theorem GSys.ug_nonneg (hn : 2 ≤ n) (x : GSys n) : 0 ≤ x.ug := by
  have hJ : 0 ≤ x.J := J_nonneg hn x.hE x.hP.posSemidef
  have h : Real.exp (-2 * x.J) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold GSys.ug
  linarith

theorem GSys.ug_lt_one (x : GSys n) : x.ug < 1 := by
  unfold GSys.ug
  have := Real.exp_pos (-2 * x.J)
  linarith

theorem GSys.ug_pos_iff (hn : 2 ≤ n) (x : GSys n) : 0 < x.ug ↔ 0 < x.J := by
  have hJ : 0 ≤ x.J := J_nonneg hn x.hE x.hP.posSemidef
  constructor
  · intro h
    by_contra hneg
    have h0 : x.J = 0 := le_antisymm (not_lt.1 hneg) hJ
    simp [GSys.ug, h0] at h
  · intro h
    have h1 : Real.exp (-2 * x.J) < 1 := by
      have h2 := Real.exp_lt_exp.2 (show -2 * x.J < 0 by linarith)
      rwa [Real.exp_zero] at h2
    unfold GSys.ug
    linarith

theorem GSys.ug_lt_of_J_lt {x y : GSys n} (h : x.J < y.J) : x.ug < y.ug := by
  unfold GSys.ug
  have := Real.exp_lt_exp.2 (show -2 * y.J < -2 * x.J by linarith)
  linarith

/-- S_u para J con `u_g`. -/
theorem GSys.ug_Su {x y : GSys n} (h : x.J = y.J) : x.ug = y.ug := by
  unfold GSys.ug
  rw [h]

/-- Cláusula de orden B para J con `u_g` (incluso estricta). -/
theorem GSys.ug_B {x y : GSys n} (h : x.J < y.J) : x.ug ≤ y.ug :=
  (GSys.ug_lt_of_J_lt h).le

theorem GSys.UT_iff_ug_pos (hn : 2 ≤ n) (x : GSys n) : x.UT ↔ 0 < x.ug :=
  (GSys.UT_iff_J_pos hn x).trans (GSys.ug_pos_iff hn x).symm

/-- D9 es el umbral de `u_g`. -/
theorem GSys.u_eq_ite_ug (hn : 2 ≤ n) (x : GSys n) : x.u = if 0 < x.ug then 1 else 0 := by
  rw [GSys.u_eq_step hn x]
  exact if_congr (GSys.ug_pos_iff hn x).symm rfl rfl

/-- Con la coexperiencia de D10, todos los sistemas conexos tienen la misma familia. -/
theorem GSys.coexp_of_connected {x : GSys n} (hc : (supportGraph x.A).Connected) :
    x.coexp = {s | s.Nonempty} := by
  ext s
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, fun i _ j _ => hc.preconnected i j⟩

/-- Ningún ψ sobre la familia de coexperiencia de D10 gradúa entre sistemas conexos. -/
theorem no_graded_psi_on_connected (ψ : Set (Finset (Fin n)) → ℝ) {x y : GSys n}
    (hx : (supportGraph x.A).Connected) (hy : (supportGraph y.A).Connected) :
    ψ x.coexp = ψ y.coexp := by
  rw [GSys.coexp_of_connected hx, GSys.coexp_of_connected hy]

#print axioms GSys.ug_pos_iff
#print axioms GSys.ug_B
#print axioms GSys.u_eq_ite_ug
#print axioms no_graded_psi_on_connected

end QAudit
