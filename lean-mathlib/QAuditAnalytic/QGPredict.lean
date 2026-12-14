import Mathlib
import QAuditAnalytic.QGRecode8

set_option linter.unnecessarySeqFocus false

open Matrix

namespace QAudit

theorem supportGraph_diag_add_smul {n : ℕ} (d : Fin n → ℝ) (O : Matrix (Fin n) (Fin n) ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    supportGraph (Matrix.diagonal d + c • O) = supportGraph O := by
  have e1 : ∀ i j : Fin n, i ≠ j → (Matrix.diagonal d + c • O) i j = c * O i j := by
    intro i j hij
    simp [Matrix.diagonal_apply_ne d hij]
  ext i j
  rw [supportGraph_adj, supportGraph_adj]
  constructor
  · rintro ⟨hij, h⟩
    refine ⟨hij, ?_⟩
    rw [e1 i j hij, e1 j i hij.symm] at h
    rcases h with h | h
    · exact Or.inl (right_ne_zero_of_mul h)
    · exact Or.inr (right_ne_zero_of_mul h)
  · rintro ⟨hij, h⟩
    refine ⟨hij, ?_⟩
    rw [e1 i j hij, e1 j i hij.symm]
    rcases h with h | h
    · exact Or.inl (mul_ne_zero hc h)
    · exact Or.inr (mul_ne_zero hc h)

theorem kappaA_diag_add_smul {n : ℕ} (d : Fin n → ℝ) (O : Matrix (Fin n) (Fin n) ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    kappaA (Matrix.diagonal d + c • O) = kappaA O := by
  unfold kappaA
  rw [supportGraph_diag_add_smul d O hc]

noncomputable def Aeps (a ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, ε; ε, a]

theorem Aeps_zero (a : ℝ) : Aeps a 0 = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Aeps]

theorem kappaA_Aeps_zero (a : ℝ) : kappaA (Aeps a 0) = 2 := by
  rw [Aeps_zero]
  exact kappaA_scalar a

theorem kappaA_Aeps_ne (a : ℝ) {ε : ℝ} (hε : ε ≠ 0) : kappaA (Aeps a ε) = 1 :=
  kappaA_two_eq_one _ (Or.inl (by simpa [Aeps] using hε))

theorem br_excludes_split (a : ℝ) {ε : ℝ} (hε : ε ≠ 0) (khat : ℕ)
    (hBR : khat = kappaA (Aeps a ε)) : khat ≠ 2 := by
  intro h
  rw [hBR, kappaA_Aeps_ne a hε] at h
  exact absurd h (by norm_num)

theorem kappa_step_discontinuous (a : ℝ) :
    ¬ Continuous (fun ε : ℝ => (kappaA (Aeps a ε) : ℝ)) := by
  intro h
  have h0 : (kappaA (Aeps a 0) : ℝ) = 2 := by
    rw [kappaA_Aeps_zero]; norm_num
  have hlim := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  simp only [h0] at hlim
  have hev : (fun _ : ℝ => (1 : ℝ)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
      (fun ε : ℝ => (kappaA (Aeps a ε) : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε
    simp [kappaA_Aeps_ne a hne]
  have hlim1 : Filter.Tendsto (fun ε : ℝ => (kappaA (Aeps a ε) : ℝ))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) :=
    Filter.Tendsto.congr' hev tendsto_const_nhds
  have := tendsto_nhds_unique hlim hlim1
  norm_num at this

theorem rival_disagrees (a : ℝ) (u : ℝ → ℕ)
    (hu : ContinuousAt (fun ε : ℝ => (u ε : ℝ)) 0) (h0 : u 0 = 2) :
    ∃ δ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < δ → u ε ≠ kappaA (Aeps a ε) := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun ε hε hlt => ?_⟩
  have hd : dist ε 0 < δ := by simpa [Real.dist_eq] using hlt
  have hc := h hd
  rw [h0] at hc
  rw [kappaA_Aeps_ne a hε]
  intro heq
  rw [heq] at hc
  norm_num [Real.dist_eq] at hc

#print axioms supportGraph_diag_add_smul
#print axioms kappaA_Aeps_ne
#print axioms br_excludes_split
#print axioms kappa_step_discontinuous
#print axioms rival_disagrees

end QAudit
