import QAuditAnalytic.QminFrontier
import Mathlib.Logic.Relation

namespace QAudit

variable {α : Type*}

/-- Q_min con guarda: J es el descriptor, d (= d_eff) es solo condición de comparabilidad. -/
structure GSpec (α : Type*) where
  T : α → α → Prop
  J : α → ℝ
  d : α → ℝ

/-- Arista guardada: intervención declarada, J no baja y d no cae más que la fracción τ. -/
def gEdge (S : GSpec α) (τ : ℝ) (s t : α) : Prop :=
  S.T s t ∧ S.J s ≤ S.J t ∧ (1 - τ) * S.d s ≤ S.d t

/-- P1 con guarda de tolerancia τ. -/
def IMg (S : GSpec α) (τ : ℝ) (u : α → ℝ) : Prop :=
  ∀ s t, gEdge S τ s t → u s ≤ u t

theorem IMg_mono_reach {S : GSpec α} {τ : ℝ} {u : α → ℝ} (hu : IMg S τ u) {s t : α}
    (h : Relation.ReflTransGen (gEdge S τ) s t) : u s ≤ u t := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (hu _ _ hbc)

/-- P2 con guarda: u es constante en las componentes fuertemente conexas del digrafo guardado. -/
theorem IMg_const_scc {S : GSpec α} {τ : ℝ} {u : α → ℝ} (hu : IMg S τ u) {s t : α}
    (h1 : Relation.ReflTransGen (gEdge S τ) s t)
    (h2 : Relation.ReflTransGen (gEdge S τ) t s) : u s = u t :=
  le_antisymm (IMg_mono_reach hu h1) (IMg_mono_reach hu h2)

open Classical in
noncomputable def reachIndG (S : GSpec α) (τ : ℝ) (s0 x : α) : ℝ :=
  if Relation.ReflTransGen (gEdge S τ) s0 x then 1 else 0

theorem reachIndG_IMg (S : GSpec α) (τ : ℝ) (s0 : α) : IMg S τ (reachIndG S τ s0) := by
  intro s t hE
  unfold reachIndG
  by_cases h : Relation.ReflTransGen (gEdge S τ) s0 s
  · have h' : Relation.ReflTransGen (gEdge S τ) s0 t := h.tail hE
    simp [h, h']
  · by_cases h' : Relation.ReflTransGen (gEdge S τ) s0 t
    · simp [h, h']
    · simp [h, h']

/-- Escape: si t no es alcanzable desde s0 en el digrafo guardado, algún grado con P1 los separa. -/
theorem IMg_escape {S : GSpec α} {τ : ℝ} {s0 t : α}
    (hn : ¬ Relation.ReflTransGen (gEdge S τ) s0 t) :
    ∃ u : α → ℝ, IMg S τ u ∧ u s0 ≠ u t := by
  refine ⟨reachIndG S τ s0, reachIndG_IMg S τ s0, ?_⟩
  have h1 : reachIndG S τ s0 s0 = 1 := by
    unfold reachIndG
    rw [if_pos Relation.ReflTransGen.refl]
  have h2 : reachIndG S τ s0 t = 0 := by
    unfold reachIndG
    rw [if_neg hn]
  rw [h1, h2]
  norm_num

/-- Con τ = 0 se recupera el orden producto (J y d no bajan). -/
theorem gEdge_zero (S : GSpec α) (s t : α) :
    gEdge S 0 s t ↔ S.T s t ∧ S.J s ≤ S.J t ∧ S.d s ≤ S.d t := by
  unfold gEdge
  rw [sub_zero, one_mul]

/-- Más tolerancia admite más pares: P1 con τ' implica P1 con τ ≤ τ' (si d ≥ 0). -/
theorem IMg_anti {S : GSpec α} {τ τ' : ℝ} {u : α → ℝ} (hd : ∀ s, 0 ≤ S.d s)
    (hτ : τ ≤ τ') (h : IMg S τ' u) : IMg S τ u := by
  intro s t ⟨hT, hJ, hdd⟩
  apply h
  refine ⟨hT, hJ, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 hτ) (hd s)]

/-- Con guarda positiva, P1 implica el P1 del orden producto. -/
theorem IMg_implies_product {S : GSpec α} {τ : ℝ} {u : α → ℝ} (hd : ∀ s, 0 ≤ S.d s)
    (hτ : 0 ≤ τ) (h : IMg S τ u) : IMg S 0 u :=
  IMg_anti hd hτ h

/-- Vacuidad del orden producto: si ninguna intervención declarada que sube J mantiene
    o sube d, el P1 del orden producto se cumple para cualquier grado u. -/
theorem IMg_zero_vacuous {S : GSpec α}
    (h : ∀ s t, S.T s t → S.J s ≤ S.J t → ¬ S.d s ≤ S.d t) (u : α → ℝ) :
    IMg S 0 u := by
  intro s t hE
  rw [gEdge_zero] at hE
  exact absurd hE.2.2 (h s t hE.1 hE.2.1)

#print axioms QAudit.IMg_const_scc
#print axioms QAudit.IMg_escape
#print axioms QAudit.IMg_anti
#print axioms QAudit.IMg_zero_vacuous

end QAudit
