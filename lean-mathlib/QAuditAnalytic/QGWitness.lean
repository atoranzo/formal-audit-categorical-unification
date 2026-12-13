import QAuditAnalytic.QGAdmissible

open Matrix

namespace QAudit

noncomputable def Aw : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1/4; 1/4, 1/2]

noncomputable def Pw : Matrix (Fin 2) (Fin 2) ℝ := !![176/105, 64/105; 64/105, 176/105]

theorem Aw_symm : Awᵀ = Aw := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Aw]

theorem Pw_stationary : Pw = Aw * Pw * Awᵀ + 1 := by
  rw [Aw_symm]
  simp only [Pw, Aw, Matrix.one_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem Pw_posDef : Pw.PosDef := by
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Pw, Matrix.conjTranspose_apply]
  · have h0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx
      funext i
      fin_cases i <;> simp [h.1, h.2]
    simp [Pw, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rcases h0 with h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 0),
        sq_nonneg (x 1)]

/-- D6: testigo de dos unidades acopladas (D1 y D5 en forma de Lyapunov). -/
noncomputable def witness : GSys 2 :=
  ⟨1, Pw, Aw, Matrix.PosDef.one, Pw_posDef, Pw_stationary⟩

theorem GSys_nonempty : Nonempty (GSys 2) := ⟨witness⟩

#print axioms GSys_nonempty

end QAudit
