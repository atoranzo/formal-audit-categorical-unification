import Mathlib

open Matrix

namespace QAudit

variable {n : ℕ}

/-- Si `T e_ii T⁻¹` no tiene entradas fuera de la diagonal, la columna `i` de `T` tiene
exactamente una entrada no nula. -/
theorem column_single {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1) (i : Fin n)
    (hdiag : ∀ k l, k ≠ l → T k i * Ti i l = 0) :
    ∃ k, T k i ≠ 0 ∧ ∀ l, l ≠ k → T l i = 0 := by
  have hsum : ∑ m, Ti i m * T m i = 1 := by
    have := congrFun (congrFun h2 i) i
    simpa [Matrix.mul_apply] using this
  have hex : ∃ m, Ti i m * T m i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    simp [hcon] at hsum
  obtain ⟨k, hk⟩ := hex
  have hTk : T k i ≠ 0 := fun h => hk (by simp [h])
  have hTik : Ti i k ≠ 0 := fun h => hk (by simp [h])
  refine ⟨k, hTk, fun l hl => ?_⟩
  exact (mul_eq_zero.mp (hdiag l k hl)).resolve_right hTik

#print axioms column_single

end QAudit
