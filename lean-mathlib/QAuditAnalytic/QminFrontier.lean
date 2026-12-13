import QAuditAnalytic.Qmin
import Mathlib.Logic.Relation

open Matrix Real

namespace QAudit

variable {α : Type*}

/-- Datos de Q_min sobre un dominio α: descriptor Φ_Q y relación T de intervenciones declaradas. -/
structure QminSpec (α : Type*) where
  desc : α → ℝ × ℝ
  T : α → α → Prop

/-- Arista del digrafo de intervenciones: intervención declarada que no baja Φ_Q (orden producto). -/
def Edge (S : QminSpec α) (s t : α) : Prop :=
  S.T s t ∧ PhiQ_le (S.desc s) (S.desc t)

/-- P1 (IM_T): para toda intervención declarada con Φ_Q(s) ≤ Φ_Q(t), u s ≤ u t. -/
def IM (S : QminSpec α) (u : α → ℝ) : Prop :=
  ∀ s t, S.T s t → PhiQ_le (S.desc s) (S.desc t) → u s ≤ u t

/-- Falsación de P1: existe una intervención declarada que sube Φ_Q y baja u. -/
theorem not_IM_iff (S : QminSpec α) (u : α → ℝ) :
    ¬ IM S u ↔ ∃ s t, S.T s t ∧ PhiQ_le (S.desc s) (S.desc t) ∧ u t < u s := by
  constructor
  · intro h
    by_contra hc
    apply h
    intro s t hT hle
    by_contra hlt
    exact hc ⟨s, t, hT, hle, not_le.mp hlt⟩
  · rintro ⟨s, t, hT, hle, hlt⟩ hIM
    exact absurd (hIM s t hT hle) (not_le.mpr hlt)

/-- u es monótona a lo largo de caminos del digrafo. -/
theorem IM_mono_reach {S : QminSpec α} {u : α → ℝ} (hu : IM S u) {s t : α}
    (h : Relation.ReflTransGen (Edge S) s t) : u s ≤ u t := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (hu _ _ hbc.1 hbc.2)

/-- P2: u es constante en cada componente fuertemente conexa. -/
theorem IM_const_scc {S : QminSpec α} {u : α → ℝ} (hu : IM S u) {s t : α}
    (h1 : Relation.ReflTransGen (Edge S) s t)
    (h2 : Relation.ReflTransGen (Edge S) t s) : u s = u t :=
  le_antisymm (IM_mono_reach hu h1) (IM_mono_reach hu h2)

open Classical in
/-- Indicador de los puntos alcanzables desde s0. -/
noncomputable def reachInd (S : QminSpec α) (s0 : α) (x : α) : ℝ :=
  if Relation.ReflTransGen (Edge S) s0 x then 1 else 0

theorem reachInd_IM (S : QminSpec α) (s0 : α) : IM S (reachInd S s0) := by
  intro s t hT hle
  have hE : Edge S s t := ⟨hT, hle⟩
  unfold reachInd
  by_cases h : Relation.ReflTransGen (Edge S) s0 s
  · have h' : Relation.ReflTransGen (Edge S) s0 t := h.tail hE
    simp [h, h']
  · by_cases h' : Relation.ReflTransGen (Edge S) s0 t
    · simp [h, h']
    · simp [h, h']

/-- Escape: si t no es alcanzable desde s0, existe un grado que cumple P1 y separa s0 de t. -/
theorem IM_escape {S : QminSpec α} {s0 t : α}
    (hn : ¬ Relation.ReflTransGen (Edge S) s0 t) :
    ∃ u : α → ℝ, IM S u ∧ u s0 ≠ u t := by
  refine ⟨reachInd S s0, reachInd_IM S s0, ?_⟩
  have h1 : reachInd S s0 s0 = 1 := by
    unfold reachInd
    rw [if_pos Relation.ReflTransGen.refl]
  have h2 : reachInd S s0 t = 0 := by
    unfold reachInd
    rw [if_neg hn]
  rw [h1, h2]
  norm_num

/-- Instancia gaussiana: Φ_Q = (J, d_eff). -/
structure GaussSys (n : ℕ) where
  E : Matrix (Fin n) (Fin n) ℝ
  P : Matrix (Fin n) (Fin n) ℝ
  A : Matrix (Fin n) (Fin n) ℝ

noncomputable def gaussSpec {n : ℕ} (T : GaussSys n → GaussSys n → Prop) :
    QminSpec (GaussSys n) :=
  ⟨fun X => PhiQ X.E X.P X.A, T⟩

#print axioms QAudit.not_IM_iff
#print axioms QAudit.IM_mono_reach
#print axioms QAudit.IM_const_scc
#print axioms QAudit.reachInd_IM
#print axioms QAudit.IM_escape

end QAudit
