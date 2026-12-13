import QAuditAnalytic.LemmaJ

open Matrix

namespace QAudit

variable {n : ℕ}

/-- Suma parcial de la serie de Lyapunov `∑ A^k E (Aᵀ)^k`. -/
def lyapPartial (A E : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ Finset.range m, A ^ k * E * (Aᵀ) ^ k

theorem lyapPartial_succ (A E : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    lyapPartial A E (m + 1) = E + A * lyapPartial A E m * Aᵀ := by
  have hk : ∀ k : ℕ, A ^ (k + 1) * E * (Aᵀ) ^ (k + 1)
      = A * (A ^ k * E * (Aᵀ) ^ k) * Aᵀ := by
    intro k
    rw [pow_succ' A k, pow_succ (Aᵀ) k]
    simp only [mul_assoc]
  unfold lyapPartial
  rw [Finset.sum_range_succ' _ m]
  simp only [hk, pow_zero, one_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]

theorem quad_conj (A S : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ (A * S * Aᵀ) *ᵥ u = (Aᵀ *ᵥ u) ⬝ᵥ S *ᵥ (Aᵀ *ᵥ u) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem lyapPartial_nonneg (A E : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ E *ᵥ u) :
    ∀ (m : ℕ) (u : Fin n → ℝ), 0 ≤ u ⬝ᵥ lyapPartial A E m *ᵥ u := by
  intro m
  induction m with
  | zero => intro u; simp [lyapPartial]
  | succ m ih =>
    intro u
    rw [lyapPartial_succ, Matrix.add_mulVec, dotProduct_add, quad_conj]
    exact add_nonneg (hE u) (ih _)

/-- La forma cuadrática de la suma parcial domina a la de `E`. -/
theorem lyapPartial_quad_ge (A E : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ E *ᵥ u) (m : ℕ) (u : Fin n → ℝ) :
    u ⬝ᵥ E *ᵥ u ≤ u ⬝ᵥ lyapPartial A E (m + 1) *ᵥ u := by
  rw [lyapPartial_succ, Matrix.add_mulVec, dotProduct_add, quad_conj]
  have := lyapPartial_nonneg A E hE m (Aᵀ *ᵥ u)
  linarith

#print axioms lyapPartial_succ
#print axioms lyapPartial_quad_ge

end QAudit
