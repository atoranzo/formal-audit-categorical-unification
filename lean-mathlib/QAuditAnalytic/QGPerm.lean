import QAuditAnalytic.LemmaJ

open Matrix

namespace QAudit

variable {n : ℕ}

theorem submatrix_sub_perm (σ : Equiv.Perm (Fin n)) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (X - Y).submatrix σ σ = X.submatrix σ σ - Y.submatrix σ σ := by
  ext i j; rfl

theorem submatrix_add_perm (σ : Equiv.Perm (Fin n)) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (X + Y).submatrix σ σ = X.submatrix σ σ + Y.submatrix σ σ := by
  ext i j; rfl

theorem transpose_submatrix_perm (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    (X.submatrix σ σ)ᵀ = Xᵀ.submatrix σ σ := by
  ext i j; rfl

theorem objective_submatrix (σ : Equiv.Perm (Fin n))
    (E P A B : Matrix (Fin n) (Fin n) ℝ) :
    objective (E.submatrix σ σ) (P.submatrix σ σ) (A.submatrix σ σ) (B.submatrix σ σ)
      = objective E P A B := by
  unfold objective
  have h : E.submatrix σ σ + (A.submatrix σ σ - B.submatrix σ σ) * P.submatrix σ σ *
      (A.submatrix σ σ - B.submatrix σ σ)ᵀ
      = (E + (A - B) * P * (A - B)ᵀ).submatrix σ σ := by
    rw [← submatrix_sub_perm, transpose_submatrix_perm, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← submatrix_add_perm]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]

theorem crosses_image (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (i j : Fin n) :
    Crosses (S.image σ) (σ i) (σ j) ↔ Crosses S i j := by
  simp only [Crosses, σ.injective.mem_finset_image]

theorem submatrix_mem_Bpi_iff (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) :
    B.submatrix σ σ ∈ Bpi S ↔ B ∈ Bpi (S.image σ) := by
  constructor
  · intro h i j hij
    obtain ⟨i', rfl⟩ := σ.surjective i
    obtain ⟨j', rfl⟩ := σ.surjective j
    exact h i' j' ((crosses_image σ S i' j').mp hij)
  · intro h i j hij
    exact h (σ i) (σ j) ((crosses_image σ S i j).mpr hij)

theorem objective_image_submatrix (σ : Equiv.Perm (Fin n))
    (E P A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    objective (E.submatrix σ σ) (P.submatrix σ σ) (A.submatrix σ σ) '' Bpi S
      = objective E P A '' Bpi (S.image σ) := by
  ext x
  constructor
  · rintro ⟨B', hB', rfl⟩
    have hB : (B'.submatrix σ.symm σ.symm).submatrix σ σ = B' := by
      ext i j; simp
    refine ⟨B'.submatrix σ.symm σ.symm, ?_, ?_⟩
    · rw [← submatrix_mem_Bpi_iff, hB]; exact hB'
    · rw [← objective_submatrix σ E P A (B'.submatrix σ.symm σ.symm), hB]
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B.submatrix σ σ, (submatrix_mem_Bpi_iff σ S B).mpr hB,
      objective_submatrix σ E P A B⟩

theorem Jcut_submatrix (σ : Equiv.Perm (Fin n))
    (E P A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    Jcut (E.submatrix σ σ) (P.submatrix σ σ) (A.submatrix σ σ) S
      = Jcut E P A (S.image σ) := by
  unfold Jcut
  rw [objective_image_submatrix]

theorem isBipartition_image (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n)}
    (hS : IsBipartition S) : IsBipartition (S.image σ) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hS
  refine ⟨⟨σ a, Finset.mem_image_of_mem σ ha⟩, ⟨σ b, ?_⟩⟩
  rw [Finset.mem_compl] at hb ⊢
  rwa [σ.injective.mem_finset_image]

theorem J_submatrix (σ : Equiv.Perm (Fin n)) (E P A : Matrix (Fin n) (Fin n) ℝ) :
    J (E.submatrix σ σ) (P.submatrix σ σ) (A.submatrix σ σ) = J E P A := by
  unfold J
  have h : (Set.range fun S : Bipartition n =>
        Jcut (E.submatrix σ σ) (P.submatrix σ σ) (A.submatrix σ σ) S.1)
      = Set.range fun S : Bipartition n => Jcut E P A S.1 := by
    ext x
    constructor
    · rintro ⟨S, rfl⟩
      exact ⟨⟨S.1.image σ, isBipartition_image σ S.2⟩, (Jcut_submatrix σ E P A S.1).symm⟩
    · rintro ⟨S, rfl⟩
      refine ⟨⟨S.1.image σ.symm, isBipartition_image σ.symm S.2⟩, ?_⟩
      show Jcut (E.submatrix σ σ) (P.submatrix σ σ) (A.submatrix σ σ) (S.1.image σ.symm)
        = Jcut E P A S.1
      have himg : (S.1.image σ.symm).image σ = S.1 := by
        rw [Finset.image_image]; simp
      rw [Jcut_submatrix, himg]
  exact congrArg sInf h

#print axioms J_submatrix

end QAudit
