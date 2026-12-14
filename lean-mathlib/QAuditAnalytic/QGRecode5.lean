import Mathlib
import QAuditAnalytic.QGRecode
import QAuditAnalytic.QGRecode4

open Matrix

namespace QAudit

variable {n : ℕ}

def eDiag (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun a => if a = i then 1 else 0)

theorem conj_eDiag_apply (T Ti : Matrix (Fin n) (Fin n) ℝ) (i k l : Fin n) :
    (T * eDiag i * Ti) k l = T k i * Ti i l := by
  rw [Matrix.mul_apply]
  simp [eDiag, Matrix.mul_diagonal]

theorem columns_single_of_preserves {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1)
    (hpres : ∀ i, recSupport (T * eDiag i * Ti) = ⊥) (i : Fin n) :
    ∃ k, T k i ≠ 0 ∧ ∀ l, l ≠ k → T l i = 0 := by
  refine column_single h2 i (fun k l hkl => ?_)
  by_contra hne
  have hadj : (recSupport (T * eDiag i * Ti)).Adj k l :=
    show k ≠ l ∧ ((T * eDiag i * Ti) k l ≠ 0 ∨ (T * eDiag i * Ti) l k ≠ 0) from
      ⟨hkl, Or.inl (by rwa [conj_eDiag_apply])⟩
  rw [hpres i] at hadj
  simp at hadj

theorem col_pos_injective {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1)
    {f : Fin n → Fin n} (hf1 : ∀ i, T (f i) i ≠ 0)
    (hf2 : ∀ i l, l ≠ f i → T l i = 0) : Function.Injective f := by
  have hsingle : ∀ i j, (Ti * T) i j = Ti i (f j) * T (f j) j := by
    intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_single (f j)
      (fun m _ hm => by rw [hf2 j m hm, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)
  intro i j hij
  by_contra hne
  have h1 : Ti i (f i) * T (f i) i = 1 := by
    rw [← hsingle, h2]; simp
  have h0 : Ti i (f j) * T (f j) j = 0 := by
    rw [← hsingle, h2]; exact Matrix.one_apply_ne hne
  rw [← hij] at h0
  have hTi : Ti i (f i) ≠ 0 := fun h => by
    rw [h, zero_mul] at h1; exact zero_ne_one h1
  rcases mul_eq_zero.mp h0 with h | h
  · exact hTi h
  · exact hf1 j (by rw [← hij]; exact h)

/-- Si `T e_ii T⁻¹` tiene soporte vacío para todo `i`, `T` es monomial:
cada columna tiene una sola entrada no nula y las posiciones forman una permutación. -/
theorem monomial_of_preserves {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1)
    (hpres : ∀ i, recSupport (T * eDiag i * Ti) = ⊥) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, T (σ i) i ≠ 0 ∧ ∀ l, l ≠ σ i → T l i = 0 := by
  choose f hf1 hf2 using columns_single_of_preserves h2 hpres
  have hinj : Function.Injective f := col_pos_injective h2 hf1 hf2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
    fun i => ⟨hf1 i, hf2 i⟩⟩

#print axioms monomial_of_preserves

end QAudit
