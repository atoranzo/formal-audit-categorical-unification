import QAuditAnalytic.QGSu
import QAuditAnalytic.QGWitnessJ

open Matrix

namespace QAudit

variable {n : ℕ}

/-- D9: grado de unidad estructural de Q_G. Vale 1 si el grafo de soporte de `A` es conexo
y 0 en caso contrario. Es una estipulación, no la componente fenomenológica de Q. -/
noncomputable def GSys.u (x : GSys n) : ℝ := by
  classical
  exact if (supportGraph x.A).Connected then 1 else 0

theorem GSys.u_eq_one {x : GSys n} (h : (supportGraph x.A).Connected) : x.u = 1 := by
  simp [GSys.u, h]

theorem GSys.u_eq_zero {x : GSys n} (h : ¬ (supportGraph x.A).Connected) : x.u = 0 := by
  simp [GSys.u, h]

/-- Por el Lema J, `u` es el escalón de `J`. -/
theorem GSys.u_eq_step (hn : 2 ≤ n) (x : GSys n) : x.u = if 0 < x.J then 1 else 0 := by
  classical
  have h : 0 < x.J ↔ (supportGraph x.A).Connected :=
    lemmaJ_stationary hn x.hE x.hP x.hstat
  by_cases hc : (supportGraph x.A).Connected
  · rw [GSys.u_eq_one hc, if_pos (h.2 hc)]
  · rw [GSys.u_eq_zero hc, if_neg (fun h' => hc (h.1 h'))]

/-- S_u para J con el `u` de D9. -/
theorem GSys.Su (hn : 2 ≤ n) {x y : GSys n} (h : x.J = y.J) : x.u = y.u := by
  rw [GSys.u_eq_step hn x, GSys.u_eq_step hn y, h]

/-- Cláusula de orden B para J con el `u` de D9. -/
theorem GSys.B (hn : 2 ≤ n) {x y : GSys n} (h : x.J < y.J) : x.u ≤ y.u := by
  rw [GSys.u_eq_step hn x, GSys.u_eq_step hn y]
  have hx : 0 ≤ x.J := J_nonneg hn x.hE x.hP.posSemidef
  have hy : 0 < y.J := lt_of_le_of_lt hx h
  rw [if_pos hy]
  split_ifs <;> norm_num

/-- Forma A9-U: `u = h ∘ J` con `h` monótona. -/
theorem GSys.u_factors (hn : 2 ≤ n) :
    ∃ h : ℝ → ℝ, Monotone h ∧ ∀ x : GSys n, x.u = h x.J := by
  refine ⟨fun t => if 0 < t then 1 else 0, ?_, fun x => GSys.u_eq_step hn x⟩
  intro a b hab
  by_cases ha : 0 < a
  · have hb : 0 < b := lt_of_lt_of_le ha hab
    simp [ha, hb]
  · simp only [ha, if_false]
    split_ifs <;> norm_num

theorem GSys.u_respects_iso (hn : 2 ≤ n) {x y : GSys n} (h : x.Iso y) : x.u = y.u :=
  GSys.Su hn (GSys.J_respects_iso h)

/-- `u` toma los dos valores: no es constante en Q_G. -/
theorem u_not_constant : ∃ x y : GSys 2, x.u ≠ y.u := by
  have h0 : xHalf.J = 0 := dsys_J _ _ _ _
  refine ⟨witness, xHalf, ?_⟩
  rw [GSys.u_eq_step (le_refl 2) witness, GSys.u_eq_step (le_refl 2) xHalf,
    if_pos witness_J_pos, h0]
  simp

#print axioms GSys.Su
#print axioms GSys.B
#print axioms GSys.u_factors
#print axioms u_not_constant

end QAudit
