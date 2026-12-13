import QAuditAnalytic.QGLyapunov

open Matrix Filter Topology

namespace QAudit

variable {n : ℕ}

theorem lyapPartial_symm {A E : Matrix (Fin n) (Fin n) ℝ} (hEt : Eᵀ = E) (m : ℕ) :
    (lyapPartial A E m)ᵀ = lyapPartial A E m := by
  induction m with
  | zero => simp [lyapPartial]
  | succ m ih =>
    rw [lyapPartial_succ, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      ih, hEt, mul_assoc]

/-- Si la serie de Lyapunov es sumable, su suma resuelve la ecuación con `P` definida positiva. -/
theorem exists_lyapunov_of_summable {A E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosDef)
    (hS : Summable fun k : ℕ => A ^ k * E * (Aᵀ) ^ k) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ P = A * P * Aᵀ + E := by
  obtain ⟨P, hsum⟩ : ∃ P, HasSum (fun k : ℕ => A ^ k * E * (Aᵀ) ^ k) P := ⟨_, hS.hasSum⟩
  have hT : Tendsto (fun m => lyapPartial A E m) atTop (𝓝 P) := hsum.tendsto_sum_nat
  have h1 : Tendsto (fun m => lyapPartial A E (m + 1)) atTop (𝓝 P) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hT
  have h2 : Tendsto (fun m => lyapPartial A E (m + 1)) atTop (𝓝 (E + A * P * Aᵀ)) :=
    (((hT.const_mul A).mul_const Aᵀ).const_add E).congr
      (fun m => (lyapPartial_succ A E m).symm)
  have hPeq : P = E + A * P * Aᵀ := tendsto_nhds_unique h1 h2
  have hEt : Eᵀ = E := by
    have := hE.1.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hTt : Tendsto (fun m => (lyapPartial A E m)ᵀ) atTop (𝓝 Pᵀ) :=
    (continuous_id.matrix_transpose.tendsto P).comp hT
  have hT' : Tendsto (fun m => (lyapPartial A E m)ᵀ) atTop (𝓝 P) := by
    simpa [lyapPartial_symm hEt] using hT
  have hPt : Pᵀ = P := tendsto_nhds_unique hTt hT'
  have hHerm : P.IsHermitian := by
    show Pᴴ = P
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hPt
  have posq : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < u ⬝ᵥ E *ᵥ u :=
    fun u hu => by simpa using hE.2 u hu
  have hE' : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ E *ᵥ u := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · exact (posq u hu).le
  have hc : ∀ x : Fin n → ℝ,
      Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => x ⬝ᵥ M *ᵥ x) := by
    intro x
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      (continuous_finset_sum _ fun j _ => (continuous_id.matrix_elem i j).mul continuous_const)
  have hq : ∀ x : Fin n → ℝ, x ⬝ᵥ E *ᵥ x ≤ x ⬝ᵥ P *ᵥ x := by
    intro x
    have hlim : Tendsto (fun m => x ⬝ᵥ lyapPartial A E (m + 1) *ᵥ x) atTop
        (𝓝 (x ⬝ᵥ P *ᵥ x)) := ((hc x).tendsto P).comp h1
    exact ge_of_tendsto hlim
      (Filter.Eventually.of_forall fun m => lyapPartial_quad_ge A E hE' m x)
  refine ⟨P, ⟨hHerm, fun x hx => ?_⟩, hPeq.trans (add_comm _ _)⟩
  simpa using lt_of_lt_of_le (posq x hx) (hq x)

#print axioms exists_lyapunov_of_summable

end QAudit
