import QAuditAnalytic.QGPerm

open Matrix

namespace QAudit

variable {n : ℕ}

theorem posDef_submatrix_perm (σ : Equiv.Perm (Fin n)) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : (M.submatrix σ σ).PosDef := by
  refine ⟨hM.1.submatrix σ, fun x hx => ?_⟩
  have hy : (x ∘ ⇑σ.symm) ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrFun h (σ i)
    simpa using this
  have h := hM.2 _ hy
  rw [Matrix.submatrix_mulVec_equiv]
  have e : star x ⬝ᵥ ((M *ᵥ (x ∘ ⇑σ.symm)) ∘ ⇑σ)
      = star (x ∘ ⇑σ.symm) ⬝ᵥ (M *ᵥ (x ∘ ⇑σ.symm)) := by
    have := Equiv.sum_comp σ
      (fun j => star (x ∘ ⇑σ.symm) j * (M *ᵥ (x ∘ ⇑σ.symm)) j)
    simpa [dotProduct] using this
  rw [e]
  exact h

theorem stationary_submatrix (σ : Equiv.Perm (Fin n))
    {E P A : Matrix (Fin n) (Fin n) ℝ} (h : P = A * P * Aᵀ + E) :
    P.submatrix σ σ
      = A.submatrix σ σ * P.submatrix σ σ * (A.submatrix σ σ)ᵀ + E.submatrix σ σ := by
  rw [transpose_submatrix_perm, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← submatrix_add_perm, ← h]

/-- Un sistema de Q_G (D1 y D5): ruido E y covarianza P definidas positivas, y P estacionaria. -/
structure GSys (n : ℕ) where
  E : Matrix (Fin n) (Fin n) ℝ
  P : Matrix (Fin n) (Fin n) ℝ
  A : Matrix (Fin n) (Fin n) ℝ
  hE : E.PosDef
  hP : P.PosDef
  hstat : P = A * P * Aᵀ + E

/-- Reetiquetado de las unidades. -/
def GSys.permute (σ : Equiv.Perm (Fin n)) (x : GSys n) : GSys n :=
  ⟨x.E.submatrix σ σ, x.P.submatrix σ σ, x.A.submatrix σ σ,
    posDef_submatrix_perm σ x.hE, posDef_submatrix_perm σ x.hP,
    stationary_submatrix σ x.hstat⟩

/-- D4: isomorfismo por permutación de unidades. -/
def GSys.Iso (x y : GSys n) : Prop := ∃ σ : Equiv.Perm (Fin n), y = x.permute σ

/-- D2: el descriptor Phi_Q^G := J. -/
noncomputable def GSys.J (x : GSys n) : ℝ := QAudit.J x.E x.P x.A

theorem GSys.J_permute (σ : Equiv.Perm (Fin n)) (x : GSys n) :
    (x.permute σ).J = x.J :=
  J_submatrix σ x.E x.P x.A

/-- Admisibilidad de J en Q_G: respeta el isomorfismo D4. -/
theorem GSys.J_respects_iso {x y : GSys n} (h : x.Iso y) : x.J = y.J := by
  obtain ⟨σ, rfl⟩ := h
  exact (GSys.J_permute σ x).symm

#print axioms GSys.J_respects_iso

end QAudit
