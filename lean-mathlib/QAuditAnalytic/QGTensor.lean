import QAuditAnalytic.LemmaJ

open Matrix

namespace QAudit

theorem J_eq_zero_of_noCross {n : ℕ} (hn : 2 ≤ n) {E P A : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosDef) (hP : P.PosDef) {S : Finset (Fin n)} (hS : IsBipartition S)
    (hA : A ∈ Bpi S) : J E P A = 0 :=
  le_antisymm
    ((J_le_Jcut (E := E) (P := P) (A := A) ⟨S, hS⟩).trans
      (Jcut_eq_zero hE hP.posSemidef hA).le)
    (J_nonneg hn hE hP.posSemidef)

/-- Suma directa de dos acoplamientos, sobre `Fin (n + m)`. -/
def tensorA {n m : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.of fun i j =>
    if h : i.val < n ∧ j.val < n then X ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else if h2 : n ≤ i.val ∧ n ≤ j.val then
      Y ⟨i.val - n, by have := i.2; omega⟩ ⟨j.val - n, by have := j.2; omega⟩
    else 0

/-- El primer bloque: los índices menores que `n`. -/
def lowBlock (n m : ℕ) : Finset (Fin (n + m)) :=
  Finset.univ.filter fun i => i.val < n

theorem tensorA_mem_Bpi {n m : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin m) ℝ) : tensorA X Y ∈ Bpi (lowBlock n m) := by
  intro i j hc
  have key : ¬ ((i.val < n ∧ j.val < n) ∨ (n ≤ i.val ∧ n ≤ j.val)) := by
    simp only [Crosses, lowBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    omega
  simp only [tensorA, Matrix.of_apply]
  rw [dif_neg (fun h => key (Or.inl h)), dif_neg (fun h => key (Or.inr h))]

theorem isBipartition_lowBlock {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsBipartition (lowBlock n m) := by
  refine ⟨⟨⟨0, by omega⟩, ?_⟩, ⟨⟨n, by omega⟩, ?_⟩⟩
  · simp [lowBlock, hn]
  · simp [lowBlock]

/-- J se anula en la suma directa de dos sistemas no vacíos. -/
theorem J_tensor_eq_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {E P : Matrix (Fin (n + m)) (Fin (n + m)) ℝ} (hE : E.PosDef) (hP : P.PosDef)
    (X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    J E P (tensorA X Y) = 0 :=
  J_eq_zero_of_noCross (by omega) hE hP (isBipartition_lowBlock hn hm)
    (tensorA_mem_Bpi X Y)

#print axioms J_eq_zero_of_noCross
#print axioms J_tensor_eq_zero

end QAudit
