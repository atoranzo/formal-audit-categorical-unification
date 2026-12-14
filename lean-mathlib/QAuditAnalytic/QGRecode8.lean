import Mathlib
import QAuditAnalytic.QGRecode7

set_option linter.unnecessarySeqFocus false

open Matrix

namespace QAudit

theorem kappaA_two_eq_one (M : Matrix (Fin 2) (Fin 2) ℝ) (h : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0) :
    kappaA M = 1 := by
  have hadj : (supportGraph M).Adj 0 1 := by
    rw [supportGraph_adj]
    exact ⟨by decide, h⟩
  have hall : ∀ v : Fin 2,
      (supportGraph M).connectedComponentMk v = (supportGraph M).connectedComponentMk 0 := by
    intro v
    fin_cases v
    · rfl
    · exact SimpleGraph.ConnectedComponent.eq.2 hadj.symm.reachable
  unfold kappaA
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨(supportGraph M).connectedComponentMk 0⟩⟩
  obtain ⟨u, rfl⟩ := cc_mk_surj M a
  obtain ⟨w, rfl⟩ := cc_mk_surj M b
  rw [hall u, hall w]

theorem kappaA_scalar (c : ℝ) : kappaA (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 2 := by
  have hb : supportGraph (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = ⊥ := by
    ext i j
    rw [supportGraph_adj]
    simp only [SimpleGraph.bot_adj, iff_false]
    rintro ⟨hij, h | h⟩
    · exact h (by simp [hij])
    · exact h (by simp [hij.symm])
  unfold kappaA
  rw [hb]
  have hbij : Function.Bijective ((⊥ : SimpleGraph (Fin 2)).connectedComponentMk) := by
    constructor
    · intro a b h
      exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp h)
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij]
  simp [Nat.card_eq_fintype_card]

theorem kappaMin_two_scalar (c : ℝ) :
    kappaMin (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 2 := by
  have hset : {k | ∃ T Ti : Matrix (Fin 2) (Fin 2) ℝ, Ti * T = 1 ∧
      kappaA (T * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Ti) = k} = {2} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, Ti, h2, hk⟩
      have h3 : T * Ti = 1 := Matrix.mul_eq_one_comm.mp h2
      have e : T * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Ti = c • 1 := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h3]
      rw [← hk, e, kappaA_scalar]
    · rintro rfl
      exact ⟨1, 1, by simp, by simp [kappaA_scalar]⟩
  unfold kappaMin
  rw [hset, csInf_singleton]

theorem kappaMin_two_nonscalar (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ¬ ∃ c : ℝ, A = c • 1) : kappaMin A = 1 := by
  have hex : ∃ T Ti : Matrix (Fin 2) (Fin 2) ℝ, Ti * T = 1 ∧ kappaA (T * A * Ti) = 1 := by
    by_cases hoff : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0
    · exact ⟨1, 1, by simp, by simpa using kappaA_two_eq_one A hoff⟩
    · push_neg at hoff
      obtain ⟨h01, h10⟩ := hoff
      have hdiag : A 1 1 ≠ A 0 0 := by
        intro h
        apply hA
        refine ⟨A 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10, h]
      let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
      let Ti : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
      have e : (T * A * Ti) 0 1 = A 1 1 - A 0 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        simp [T, Ti, h01, h10] <;> ring
      refine ⟨T, Ti, ?_, kappaA_two_eq_one _ (Or.inl ?_)⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [T, Ti, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [e]
        exact sub_ne_zero.2 hdiag
  obtain ⟨T, Ti, h2, hk⟩ := hex
  have hmem : 1 ∈ {k | ∃ T Ti : Matrix (Fin 2) (Fin 2) ℝ, Ti * T = 1 ∧
      kappaA (T * A * Ti) = k} := ⟨T, Ti, h2, hk⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · obtain ⟨S, Si, _, hk'⟩ := Nat.sInf_mem (⟨1, hmem⟩ : Set.Nonempty {k | ∃ T Ti :
      Matrix (Fin 2) (Fin 2) ℝ, Ti * T = 1 ∧ kappaA (T * A * Ti) = k})
    have hp := kappaA_pos (by norm_num : 0 < 2) (S * A * Si)
    unfold kappaMin
    omega

#print axioms kappaMin_two_scalar
#print axioms kappaMin_two_nonscalar

end QAudit
