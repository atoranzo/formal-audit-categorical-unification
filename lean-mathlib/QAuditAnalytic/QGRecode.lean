import Mathlib

set_option linter.unnecessarySeqFocus false

namespace QAudit

/-- Support graph of a real square matrix (same convention as the Q_G test bench). -/
def recSupport {m : Type*} (A : Matrix m m ℝ) : SimpleGraph m where
  Adj i j := i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0)
  symm := fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩
  loopless := fun _ h => h.1 rfl

def recA0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
def recT  : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
def recTi : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]

theorem recT_mul_recTi : recT * recTi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [recT, recTi, Matrix.mul_apply, Fin.sum_univ_two]

theorem rec_conj_eq : recT * recA0 * recTi = !![1, 1; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [recT, recA0, recTi, Matrix.mul_apply, Fin.sum_univ_two]

theorem recA0_graph_bot : recSupport recA0 = ⊥ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [recSupport, recA0]

theorem recA0_not_connected : ¬ (recSupport recA0).Connected := by
  intro h
  have h01 := h.preconnected 0 1
  rw [recA0_graph_bot] at h01
  simp at h01

theorem rec_conj_connected : (recSupport (recT * recA0 * recTi)).Connected := by
  rw [rec_conj_eq]
  have hadj : (recSupport !![(1:ℝ), 1; 0, 2]).Adj 0 1 := by
    simp [recSupport]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable

/-- The number of connected components of the support graph is not invariant under
invertible linear recodings: a diagonal (disconnected) matrix is conjugate to a connected one. -/
theorem kappa_not_recoding_invariant :
    ∃ (A M Mi : Matrix (Fin 2) (Fin 2) ℝ), M * Mi = 1 ∧
      ¬ (recSupport A).Connected ∧ (recSupport (M * A * Mi)).Connected :=
  ⟨recA0, recT, recTi, recT_mul_recTi, recA0_not_connected, rec_conj_connected⟩

#print axioms kappa_not_recoding_invariant

end QAudit
