import QAuditAnalytic.QGAdmissible

open Matrix

namespace QAudit

variable {n : ℕ}

theorem quad_stationary {E P A : Matrix (Fin n) (Fin n) ℝ} (hstat : P = A * P * Aᵀ + E)
    (u : Fin n → ℝ) :
    u ⬝ᵥ P *ᵥ u = (Aᵀ *ᵥ u) ⬝ᵥ P *ᵥ (Aᵀ *ᵥ u) + u ⬝ᵥ E *ᵥ u := by
  have h1 : P *ᵥ u = A *ᵥ (P *ᵥ (Aᵀ *ᵥ u)) + E *ᵥ u := by
    conv_lhs => rw [hstat]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h2 : u ⬝ᵥ (A *ᵥ (P *ᵥ (Aᵀ *ᵥ u))) = (Aᵀ *ᵥ u) ⬝ᵥ (P *ᵥ (Aᵀ *ᵥ u)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [h1, dotProduct_add, h2]

/-- Forma real de "todo autovalor complejo de `Aᵀ` tiene módulo menor que 1". -/
theorem stable_of_lyapunov {E P A : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosDef)
    (hP : P.PosDef) (hstat : P = A * P * Aᵀ + E) (a b : ℝ) (x y : Fin n → ℝ)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hX : Aᵀ *ᵥ x = a • x - b • y)
    (hY : Aᵀ *ᵥ y = b • x + a • y) : a ^ 2 + b ^ 2 < 1 := by
  have posq : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.PosDef → ∀ u : Fin n → ℝ, u ≠ 0 →
      0 < u ⬝ᵥ M *ᵥ u := fun M hM u hu => by simpa using hM.2 u hu
  have nonneg : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.PosDef → ∀ u : Fin n → ℝ,
      0 ≤ u ⬝ᵥ M *ᵥ u := by
    intro M hM u
    by_cases hu : u = 0
    · subst hu; simp
    · exact (posq M hM u hu).le
  have hS : 0 < (x ⬝ᵥ P *ᵥ x + y ⬝ᵥ P *ᵥ y) := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (posq P hP x hx) (nonneg P hP y)
    · exact add_pos_of_nonneg_of_pos (nonneg P hP x) (posq P hP y hy)
  have hT : 0 < (x ⬝ᵥ E *ᵥ x + y ⬝ᵥ E *ᵥ y) := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (posq E hE x hx) (nonneg E hE y)
    · exact add_pos_of_nonneg_of_pos (nonneg E hE x) (posq E hE y hy)
  have e1 : (Aᵀ *ᵥ x) ⬝ᵥ P *ᵥ (Aᵀ *ᵥ x) + (Aᵀ *ᵥ y) ⬝ᵥ P *ᵥ (Aᵀ *ᵥ y)
      = (a ^ 2 + b ^ 2) * (x ⬝ᵥ P *ᵥ x + y ⬝ᵥ P *ᵥ y) := by
    rw [hX, hY]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    ring
  have hx := quad_stationary hstat x
  have hy' := quad_stationary hstat y
  by_contra h
  push_neg at h
  have h3 : (1 - (a ^ 2 + b ^ 2)) * (x ⬝ᵥ P *ᵥ x + y ⬝ᵥ P *ᵥ y) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hS.le
  nlinarith [hx, hy', e1, h3, hT]

/-- Todo sistema de Q_G es estable en este sentido. -/
theorem GSys.eigen_lt_one (s : GSys n) (a b : ℝ) (x y : Fin n → ℝ)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hX : s.Aᵀ *ᵥ x = a • x - b • y)
    (hY : s.Aᵀ *ᵥ y = b • x + a • y) : a ^ 2 + b ^ 2 < 1 :=
  stable_of_lyapunov s.hE s.hP s.hstat a b x y hxy hX hY

#print axioms stable_of_lyapunov
#print axioms GSys.eigen_lt_one

end QAudit
