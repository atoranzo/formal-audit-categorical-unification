import Mathlib
import QAuditAnalytic.QGRecode8

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Matrix

namespace QAudit

variable {n : ℕ}

theorem kappaA_star (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin n)
    (h : ∀ k, k ≠ p → C p k ≠ 0) : kappaA C = 1 := by
  have hall : ∀ v : Fin n,
      (supportGraph C).connectedComponentMk v = (supportGraph C).connectedComponentMk p := by
    intro v
    by_cases hv : v = p
    · rw [hv]
    · have hadj : (supportGraph C).Adj p v := by
        rw [supportGraph_adj]
        exact ⟨fun e => hv e.symm, Or.inl (h v hv)⟩
      exact SimpleGraph.ConnectedComponent.eq.2 hadj.symm.reachable
  unfold kappaA
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨(supportGraph C).connectedComponentMk p⟩⟩
  obtain ⟨u, rfl⟩ := cc_mk_surj C a
  obtain ⟨w, rfl⟩ := cc_mk_surj C b
  rw [hall u, hall w]

noncomputable def Nmat (p q : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = q ∧ j ≠ p ∧ j ≠ q then t else 0

theorem Nmat_sq (p q : Fin n) (t : ℝ) : Nmat p q t * Nmat p q t = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Nmat, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases h1 : m = q
  · simp [h1]
  · simp [h1]

theorem Nmat_row (p q : Fin n) (hpq : p ≠ q) (t : ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) : (Nmat p q t * X) p k = 0 := by
  simp only [Matrix.mul_apply, Nmat, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro m _
  simp [hpq]

theorem Nmat_right (B : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (t : ℝ) (k : Fin n) :
    (B * Nmat p q t) p k = if k ≠ p ∧ k ≠ q then B p q * t else 0 := by
  simp only [Matrix.mul_apply, Nmat, Matrix.of_apply]
  by_cases hk : k ≠ p ∧ k ≠ q
  · rw [if_pos hk, Finset.sum_eq_single q]
    · have hc : q = q ∧ k ≠ p ∧ k ≠ q := ⟨rfl, hk⟩
      rw [if_pos hc]
    · intro m _ hm
      have h2 : ¬ (m = q ∧ k ≠ p ∧ k ≠ q) := fun h => hm h.1
      rw [if_neg h2, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ q) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro m _
    have h2 : ¬ (m = q ∧ k ≠ p ∧ k ≠ q) := fun h => hk h.2
    rw [if_neg h2, mul_zero]

theorem exists_star_conj (B : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) (hpq : p ≠ q)
    (hB : B p q ≠ 0) :
    ∃ T Ti : Matrix (Fin n) (Fin n) ℝ, Ti * T = 1 ∧ kappaA (T * B * Ti) = 1 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ (Finset.univ.image (fun k : Fin n => -B p k / B p q)) := by
    first
      | exact Infinite.exists_notMem_finset _
      | exact Infinite.exists_not_mem_finset _
  have hsq := Nmat_sq p q t
  refine ⟨1 - Nmat p q t, 1 + Nmat p q t, ?_, ?_⟩
  · calc (1 + Nmat p q t) * (1 - Nmat p q t) = 1 - Nmat p q t * Nmat p q t := by noncomm_ring
      _ = 1 := by rw [hsq]; simp
  · apply kappaA_star _ p
    intro k hk
    have key : ((1 - Nmat p q t) * B * (1 + Nmat p q t)) p k
        = B p k + (B * Nmat p q t) p k := by
      rw [Matrix.mul_assoc, sub_mul, one_mul, Matrix.sub_apply, Nmat_row p q hpq, sub_zero,
        mul_add, mul_one, Matrix.add_apply]
    rw [key, Nmat_right]
    by_cases hkq : k = q
    · subst hkq
      simp [hB]
    · have hc : k ≠ p ∧ k ≠ q := ⟨hk, hkq⟩
      rw [if_pos hc]
      intro h0
      apply ht
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_univ _, ?_⟩
      rw [div_eq_iff hB]
      first | linarith | nlinarith [h0]

noncomputable def Eij (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

theorem Eij_sq (i j : Fin n) (hij : i ≠ j) : Eij i j * Eij i j = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Eij, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases h1 : m = j
  · have h2 : ¬ (m = i ∧ b = j) := fun h => hij (h.1.symm.trans h1)
    rw [if_neg h2, mul_zero]
  · have h2 : ¬ (a = i ∧ m = j) := fun h => h1 h.2
    rw [if_neg h2, zero_mul]

theorem Eij_mul (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (Eij i j * X) a b = if a = i then X j b else 0 := by
  simp only [Matrix.mul_apply, Eij, Matrix.of_apply]
  by_cases ha : a = i
  · rw [if_pos ha, Finset.sum_eq_single j]
    · have hc : a = i ∧ j = j := ⟨ha, rfl⟩
      rw [if_pos hc, one_mul]
    · intro m _ hm
      have h2 : ¬ (a = i ∧ m = j) := fun h => hm h.2
      rw [if_neg h2, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro m _
    have h2 : ¬ (a = i ∧ m = j) := fun h => ha h.1
    rw [if_neg h2, zero_mul]

theorem mul_Eij (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (X * Eij i j) a b = if b = j then X a i else 0 := by
  simp only [Matrix.mul_apply, Eij, Matrix.of_apply]
  by_cases hb : b = j
  · rw [if_pos hb, Finset.sum_eq_single i]
    · have hc : i = i ∧ b = j := ⟨rfl, hb⟩
      rw [if_pos hc, mul_one]
    · intro m _ hm
      have h2 : ¬ (m = i ∧ b = j) := fun h => hm h.1
      rw [if_neg h2, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro m _
    have h2 : ¬ (m = i ∧ b = j) := fun h => hb h.2
    rw [if_neg h2, mul_zero]

theorem exists_offdiag_conj (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ¬ ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ S Si : Matrix (Fin n) (Fin n) ℝ, Si * S = 1 ∧
      ∃ p q : Fin n, p ≠ q ∧ (S * A * Si) p q ≠ 0 := by
  by_cases h : ∃ i j : Fin n, i ≠ j ∧ A i j ≠ 0
  · obtain ⟨i, j, hij, hA'⟩ := h
    exact ⟨1, 1, by simp, i, j, hij, by simpa using hA'⟩
  · push_neg at h
    have h0 : 0 < n := by omega
    have hd : ∃ i j : Fin n, A i i ≠ A j j := by
      by_contra hc
      push_neg at hc
      apply hA
      refine ⟨A ⟨0, h0⟩ ⟨0, h0⟩, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hc i ⟨0, h0⟩]
      · simp [Matrix.one_apply, hij, h i j hij]
    obtain ⟨i, j, hne⟩ := hd
    have hij : i ≠ j := fun e => hne (by rw [e])
    have hsq := Eij_sq i j hij
    refine ⟨1 + Eij i j, 1 - Eij i j, ?_, i, j, hij, ?_⟩
    · calc (1 - Eij i j) * (1 + Eij i j) = 1 - Eij i j * Eij i j := by noncomm_ring
        _ = 1 := by rw [hsq]; simp
    · have e : ((1 + Eij i j) * A * (1 - Eij i j))
          = A + Eij i j * A - A * Eij i j - Eij i j * A * Eij i j := by noncomm_ring
      have e2 : ((1 + Eij i j) * A * (1 - Eij i j)) i j = A j j - A i i := by
        rw [e]
        simp only [Matrix.add_apply, Matrix.sub_apply, Eij_mul, mul_Eij,
          eq_self_iff_true, ↓reduceIte]
        rw [h i j hij, h j i hij.symm]
        ring
      rw [e2]
      exact sub_ne_zero.2 (Ne.symm hne)

theorem kappaMin_nonscalar (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ¬ ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ)) : kappaMin A = 1 := by
  obtain ⟨S, Si, hS, p, q, hpq, hne⟩ := exists_offdiag_conj hn A hA
  obtain ⟨T, Ti, hT, hk⟩ := exists_star_conj (S * A * Si) p q hpq hne
  have h2 : (Si * Ti) * (T * S) = 1 := by
    calc (Si * Ti) * (T * S) = Si * (Ti * T) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT]; simp [hS]
  have h3 : (T * S) * A * (Si * Ti) = T * (S * A * Si) * Ti := by
    simp only [Matrix.mul_assoc]
  have hmem : 1 ∈ {k | ∃ T Ti : Matrix (Fin n) (Fin n) ℝ, Ti * T = 1 ∧
      kappaA (T * A * Ti) = k} := ⟨T * S, Si * Ti, h2, by rw [h3]; exact hk⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · obtain ⟨S', Si', _, hk'⟩ := Nat.sInf_mem (⟨1, hmem⟩ : Set.Nonempty {k | ∃ T Ti :
      Matrix (Fin n) (Fin n) ℝ, Ti * T = 1 ∧ kappaA (T * A * Ti) = k})
    have hp := kappaA_pos (by omega : 0 < n) (S' * A * Si')
    unfold kappaMin
    omega

#print axioms exists_star_conj
#print axioms exists_offdiag_conj
#print axioms kappaMin_nonscalar

end QAudit
