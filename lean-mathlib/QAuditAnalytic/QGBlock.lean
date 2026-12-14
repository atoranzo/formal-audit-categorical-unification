import Mathlib
import QAuditAnalytic.QGRecode7

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Matrix

namespace QAudit

variable {n : ℕ}

theorem ent_ne {a d ε : ℝ} (hε : ε ≠ 0) (h : a ≠ 0 → d = 0) :
    a + ε * d ≠ 0 ↔ a ≠ 0 ∨ d ≠ 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [hε]
  · have hd := h ha
    subst hd
    simp [ha]

theorem supportGraph_add_smul_disjoint (A0 D : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ i j, A0 i j ≠ 0 → D i j = 0) {ε : ℝ} (hε : ε ≠ 0) :
    supportGraph (A0 + ε • D) = supportGraph A0 ⊔ supportGraph D := by
  ext i j
  rw [SimpleGraph.sup_adj, supportGraph_adj, supportGraph_adj, supportGraph_adj]
  have e1 := ent_ne hε (hd i j)
  have e2 := ent_ne hε (hd j i)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e1, e2]
  tauto

theorem cc_finite (G : SimpleGraph (Fin n)) : Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk (by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩)

theorem cc_map_surj {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    Function.Surjective
      (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE h)) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨G.connectedComponentMk v, rfl⟩

theorem kappa_card_le_of_le {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    Nat.card H.ConnectedComponent ≤ Nat.card G.ConnectedComponent := by
  haveI := cc_finite G
  exact Nat.card_le_card_of_surjective _ (cc_map_surj h)

theorem kappa_card_lt_of_edge {G H : SimpleGraph (Fin n)} (h : G ≤ H) {i j : Fin n}
    (hH : H.Adj i j) (hG : ¬ G.Reachable i j) :
    Nat.card H.ConnectedComponent < Nat.card G.ConnectedComponent := by
  haveI := cc_finite G
  haveI := cc_finite H
  letI := Fintype.ofFinite G.ConnectedComponent
  letI := Fintype.ofFinite H.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_surjective_not_injective
    (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE h))
    (cc_map_surj h) ?_
  intro hinj
  have heq : G.connectedComponentMk i = G.connectedComponentMk j :=
    hinj (SimpleGraph.ConnectedComponent.eq.2 hH.reachable)
  exact hG (SimpleGraph.ConnectedComponent.eq.1 heq)

theorem kappaA_add_smul_const (A0 D : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ i j, A0 i j ≠ 0 → D i j = 0) {ε ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0) :
    kappaA (A0 + ε • D) = kappaA (A0 + ε' • D) := by
  unfold kappaA
  rw [supportGraph_add_smul_disjoint A0 D hd hε, supportGraph_add_smul_disjoint A0 D hd hε']

theorem kappaA_add_smul_le (A0 D : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ i j, A0 i j ≠ 0 → D i j = 0) {ε : ℝ} (hε : ε ≠ 0) :
    kappaA (A0 + ε • D) ≤ kappaA A0 := by
  unfold kappaA
  rw [supportGraph_add_smul_disjoint A0 D hd hε]
  exact kappa_card_le_of_le le_sup_left

theorem kappaA_add_smul_lt (A0 D : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ i j, A0 i j ≠ 0 → D i j = 0) {ε : ℝ} (hε : ε ≠ 0) {i j : Fin n}
    (hD : D i j ≠ 0) (hR : ¬ (supportGraph A0).Reachable i j) :
    kappaA (A0 + ε • D) < kappaA A0 := by
  have hij : i ≠ j := by
    rintro rfl
    exact hR (SimpleGraph.Reachable.refl _)
  have hadj : (supportGraph A0 ⊔ supportGraph D).Adj i j := by
    rw [SimpleGraph.sup_adj]
    right
    rw [supportGraph_adj]
    exact ⟨hij, Or.inl hD⟩
  unfold kappaA
  rw [supportGraph_add_smul_disjoint A0 D hd hε]
  exact kappa_card_lt_of_edge le_sup_left hadj hR

theorem block_disjoint (β : Fin n → ℕ) (A0 D : Matrix (Fin n) (Fin n) ℝ)
    (hA0 : ∀ i j, β i ≠ β j → A0 i j = 0) (hD : ∀ i j, β i = β j → D i j = 0) :
    ∀ i j, A0 i j ≠ 0 → D i j = 0 := by
  intro i j h
  apply hD
  by_contra hne
  exact h (hA0 i j hne)

/-- Escalón para bloques de tamaño y número arbitrarios. -/
theorem weak_coupling_blocks (β : Fin n → ℕ) (A0 D : Matrix (Fin n) (Fin n) ℝ)
    (hA0 : ∀ i j, β i ≠ β j → A0 i j = 0) (hD : ∀ i j, β i = β j → D i j = 0) :
    (∀ ε ε' : ℝ, ε ≠ 0 → ε' ≠ 0 → kappaA (A0 + ε • D) = kappaA (A0 + ε' • D)) ∧
    (∀ ε : ℝ, ε ≠ 0 → kappaA (A0 + ε • D) ≤ kappaA A0) ∧
    (∀ ε : ℝ, ε ≠ 0 → ∀ i j : Fin n, D i j ≠ 0 → ¬ (supportGraph A0).Reachable i j →
      kappaA (A0 + ε • D) < kappaA A0 ∧ kappaA (A0 + (0 : ℝ) • D) = kappaA A0) := by
  have hd := block_disjoint β A0 D hA0 hD
  refine ⟨fun ε ε' h h' => kappaA_add_smul_const A0 D hd h h',
    fun ε h => kappaA_add_smul_le A0 D hd h, ?_⟩
  intro ε hε i j hDij hR
  exact ⟨kappaA_add_smul_lt A0 D hd hε hDij hR, by simp⟩

#print axioms supportGraph_add_smul_disjoint
#print axioms kappaA_add_smul_lt
#print axioms weak_coupling_blocks

end QAudit
