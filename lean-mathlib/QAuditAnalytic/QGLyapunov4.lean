import QAuditAnalytic.QGLyapunov3

open Matrix Filter Topology
open scoped Matrix.Norms.Operator NNReal ENNReal

namespace QAudit

variable {n : ℕ}

theorem entry_norm_le (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  have h1 : ‖M i j‖₊ ≤ ∑ j', ‖M i j'‖₊ :=
    Finset.single_le_sum (f := fun j' => ‖M i j'‖₊) (fun _ _ => zero_le _) (Finset.mem_univ j)
  have h2 : (∑ j', ‖M i j'‖₊) ≤ ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun i => ∑ j', ‖M i j'‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

/-- Radio espectral complejo < 1 implica decaimiento geométrico de las entradas de `A ^ k`. -/
theorem geom_bound_of_spectrum (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ∀ μ ∈ spectrum ℂ ((algebraMap ℝ ℂ).mapMatrix A), ‖μ‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ i j, |(A ^ k) i j| ≤ r ^ k := by
  haveI : NeZero n := ⟨hn.ne'⟩
  set Ac : Matrix (Fin n) (Fin n) ℂ := (algebraMap ℝ ℂ).mapMatrix A with hAc
  have hne : (spectrum ℂ Ac).Nonempty := spectrum.nonempty Ac
  obtain ⟨μ0, hμ0, hmax⟩ :=
    (spectrum.isCompact Ac).exists_isMaxOn hne continuous_norm.continuousOn
  have hμ1 : ‖μ0‖ < 1 := hρ μ0 hμ0
  set s : ℝ := (‖μ0‖ + 1) / 2 with hs
  have hs0 : ‖μ0‖ < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have hs_nn : 0 ≤ s := le_trans (norm_nonneg _) hs0.le
  have hspec : ∀ k ∈ spectrum ℂ Ac, ‖k‖₊ < s.toNNReal := by
    intro k hk
    have : ‖k‖ < s := lt_of_le_of_lt (isMaxOn_iff.1 hmax k hk) hs0
    exact Real.lt_toNNReal_iff_coe_lt.2 (by simpa using this)
  have hρlt : spectralRadius ℂ Ac < ((s.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    spectrum.spectralRadius_lt_of_forall_lt_of_nonempty hne hspec
  have hG := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius Ac
  have hev : ∀ᶠ k : ℕ in atTop,
      ((‖Ac ^ k‖₊ : ℝ≥0) : ℝ≥0∞) ^ (1 / (k : ℝ)) < ((s.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    hG.eventually (gt_mem_nhds hρlt)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hev.and (Filter.eventually_ge_atTop 1))
  refine ⟨s, hs_nn, hs1, K, fun k hk i j => ?_⟩
  obtain ⟨hlt, hk1⟩ := hK k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ((‖Ac ^ k‖₊ : ℝ≥0) : ℝ≥0∞) ^ (1 / (k : ℝ))
      = (((‖Ac ^ k‖₊ : ℝ≥0) ^ (1 / (k : ℝ)) : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_rpow_of_nonneg (‖Ac ^ k‖₊) (y := 1 / (k : ℝ)) (by positivity)).symm
  rw [h1] at hlt
  have h2 : (‖Ac ^ k‖₊ : ℝ≥0) ^ (1 / (k : ℝ)) < s.toNNReal := ENNReal.coe_lt_coe.1 hlt
  have h3 : ‖Ac ^ k‖₊ ≤ s.toNNReal ^ k := by
    calc ‖Ac ^ k‖₊ = ((‖Ac ^ k‖₊ : ℝ≥0) ^ (1 / (k : ℝ))) ^ k := by
          rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, one_div, inv_mul_cancel₀ hk0,
            NNReal.rpow_one]
      _ ≤ s.toNNReal ^ k := pow_le_pow_left₀ (zero_le _) h2.le k
  have h4 : ‖Ac ^ k‖ ≤ s ^ k := by
    have := NNReal.coe_le_coe.2 h3
    simpa [Real.coe_toNNReal _ hs_nn] using this
  have hAk : Ac ^ k = (algebraMap ℝ ℂ).mapMatrix (A ^ k) := (map_pow _ A k).symm
  calc |(A ^ k) i j| = ‖((algebraMap ℝ ℂ).mapMatrix (A ^ k)) i j‖ := by
        simp [RingHom.mapMatrix_apply]
    _ ≤ ‖(algebraMap ℝ ℂ).mapMatrix (A ^ k)‖ := entry_norm_le _ i j
    _ = ‖Ac ^ k‖ := by rw [hAk]
    _ ≤ s ^ k := h4

/-- Si el espectro complejo de `A` está en el disco unidad abierto y `E ≻ 0`, existe `P ≻ 0`
con `P = A P Aᵀ + E`. -/
theorem exists_lyapunov_of_spectrum (hn : 0 < n) {A E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosDef)
    (hρ : ∀ μ ∈ spectrum ℂ ((algebraMap ℝ ℂ).mapMatrix A), ‖μ‖ < 1) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ P = A * P * Aᵀ + E := by
  obtain ⟨r, hr0, hr1, K, hK⟩ := geom_bound_of_spectrum hn hρ
  exact exists_lyapunov_of_summable hE (summable_of_geom_bound hr0 hr1 hK)

#print axioms geom_bound_of_spectrum
#print axioms exists_lyapunov_of_spectrum

end QAudit
