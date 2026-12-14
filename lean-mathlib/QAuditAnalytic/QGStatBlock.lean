import Mathlib
import QAuditAnalytic.QGBlock
import QAuditAnalytic.QGKmin
import QAuditAnalytic.QGStation

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Matrix

namespace QAudit

variable {n : ℕ}

theorem kappaA_scalar_n (c : ℝ) : kappaA (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = n := by
  have hb : supportGraph (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = ⊥ := by
    ext i j
    rw [supportGraph_adj]
    simp only [SimpleGraph.bot_adj, iff_false]
    rintro ⟨hij, h | h⟩
    · exact h (by simp [hij])
    · exact h (by simp [hij.symm])
  unfold kappaA
  rw [hb]
  have hbij : Function.Bijective ((⊥ : SimpleGraph (Fin n)).connectedComponentMk) := by
    constructor
    · intro a b h
      exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp h)
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij]
  simp [Nat.card_eq_fintype_card]

theorem kappaMin_scalar_n (c : ℝ) :
    kappaMin (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = n := by
  have hset : {k | ∃ T Ti : Matrix (Fin n) (Fin n) ℝ, Ti * T = 1 ∧
      kappaA (T * (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * Ti) = k} = {n} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, Ti, h2, hk⟩
      have h3 : T * Ti = 1 := Matrix.mul_eq_one_comm.mp h2
      have e : T * (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * Ti = c • 1 := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h3]
      rw [← hk, e, kappaA_scalar_n]
    · rintro rfl
      exact ⟨1, 1, by simp, by simp [kappaA_scalar_n]⟩
  unfold kappaMin
  rw [hset, csInf_singleton]

theorem kappaMin_dichotomy (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (kappaMin A = 1 ∧ ¬ ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ)) ∨
    (kappaMin A = n ∧ ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  by_cases h : ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ)
  · right
    obtain ⟨c, rfl⟩ := h
    exact ⟨kappaMin_scalar_n c, c, rfl⟩
  · left
    exact ⟨kappaMin_nonscalar hn A h, h⟩

theorem posDef_one_sub_mul_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (hF : ∑ i, ∑ j, A i j ^ 2 < 1) : (1 - A * Aᵀ).PosDef := by
  refine ⟨?_, fun x hx => ?_⟩
  · show (1 - A * Aᵀ)ᴴ = 1 - A * Aᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  · have hs : star x = x := by
      funext i
      simp
    rw [hs]
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := by
      have h1 : x i0 * x i0 ≤ x ⬝ᵥ x :=
        Finset.single_le_sum (f := fun j => x j * x j)
          (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i0)
      exact lt_of_lt_of_le (mul_self_pos.2 hi0) h1
    have hy : (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) ≤ (∑ i, ∑ j, A i j ^ 2) * (x ⬝ᵥ x) := by
      have hxx' : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
      have step : ∀ j, (Aᵀ *ᵥ x) j * (Aᵀ *ᵥ x) j ≤ (∑ i, A i j ^ 2) * (x ⬝ᵥ x) := by
        intro j
        have hj : (Aᵀ *ᵥ x) j = ∑ i, A i j * x i := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [hj, hxx', ← sq]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => A i j) x
      calc (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) = ∑ j, (Aᵀ *ᵥ x) j * (Aᵀ *ᵥ x) j := rfl
        _ ≤ ∑ j, (∑ i, A i j ^ 2) * (x ⬝ᵥ x) := Finset.sum_le_sum (fun j _ => step j)
        _ = (∑ i, ∑ j, A i j ^ 2) * (x ⬝ᵥ x) := by
          rw [← Finset.sum_mul, Finset.sum_comm]
    have e : x ⬝ᵥ ((1 - A * Aᵀ) *ᵥ x) = x ⬝ᵥ x - (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [e]
    nlinarith [mul_pos (sub_pos.2 hF) hxx, hy]

noncomputable def sysOfNorm (A : Matrix (Fin n) (Fin n) ℝ) (hF : ∑ i, ∑ j, A i j ^ 2 < 1) :
    GSys n :=
  ⟨1 - A * Aᵀ, 1, A, posDef_one_sub_mul_transpose A hF, Matrix.PosDef.one, by
    rw [Matrix.mul_one]
    abel⟩

theorem weak_coupling_blocks_stationary (β : Fin n → ℕ) (A0 D : Matrix (Fin n) (Fin n) ℝ)
    (hA0 : ∀ i j, β i ≠ β j → A0 i j = 0) (hD : ∀ i j, β i = β j → D i j = 0)
    (hF : ∑ i, ∑ j, A0 i j ^ 2 < 1) :
    (∃ x0 : GSys n, x0.A = A0 ∧ x0.kappa = kappaA A0) ∧
    ∃ δ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < δ → ∀ i j : Fin n, D i j ≠ 0 →
      ¬ (supportGraph A0).Reachable i j →
      ∃ x : GSys n, x.A = A0 + ε • D ∧ x.kappa < kappaA A0 := by
  have hd := block_disjoint β A0 D hA0 hD
  refine ⟨⟨sysOfNorm A0 hF, rfl, rfl⟩, ?_⟩
  have hc : Continuous (fun ε : ℝ => ∑ i, ∑ j, (A0 i j + ε * D i j) ^ 2) := by
    first | fun_prop | continuity
  have hev : ∀ᶠ ε in nhds (0 : ℝ), (∑ i, ∑ j, (A0 i j + ε * D i j) ^ 2) < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hF)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hlt i j hDij hR
  have hF' : ∑ a, ∑ b, (A0 + ε • D) a b ^ 2 < 1 := by
    have := hball (y := ε) (by rw [Real.dist_eq, sub_zero]; exact hlt)
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using this
  refine ⟨sysOfNorm (A0 + ε • D) hF', rfl, ?_⟩
  rw [GSys.kappa_eq_kappaA]
  exact kappaA_add_smul_lt A0 D hd hε hDij hR

#print axioms kappaMin_dichotomy
#print axioms posDef_one_sub_mul_transpose
#print axioms weak_coupling_blocks_stationary

end QAudit
