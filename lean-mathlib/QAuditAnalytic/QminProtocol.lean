import QAuditAnalytic.QminGuard

namespace QAudit

variable {α : Type*}

/-- P1 para una relación arbitraria R de pares admitidos. -/
def IMr (R : α → α → Prop) (u : α → ℝ) : Prop :=
  ∀ s t, R s t → u s ≤ u t

theorem IMr_mono_reach {R : α → α → Prop} {u : α → ℝ} (hu : IMr R u) {s t : α}
    (h : Relation.ReflTransGen R s t) : u s ≤ u t := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (hu _ _ hbc)

theorem IMr_const_scc {R : α → α → Prop} {u : α → ℝ} (hu : IMr R u) {s t : α}
    (h1 : Relation.ReflTransGen R s t) (h2 : Relation.ReflTransGen R t s) :
    u s = u t :=
  le_antisymm (IMr_mono_reach hu h1) (IMr_mono_reach hu h2)

theorem IMr_escape {R : α → α → Prop} {s0 t : α}
    (hn : ¬ Relation.ReflTransGen R s0 t) :
    ∃ u : α → ℝ, IMr R u ∧ u s0 ≠ u t := by
  classical
  refine ⟨fun x => if Relation.ReflTransGen R s0 x then (1:ℝ) else 0, ?_, ?_⟩
  · intro s t hE
    by_cases h : Relation.ReflTransGen R s0 s
    · have h' : Relation.ReflTransGen R s0 t := h.tail hE
      simp [h, h']
    · by_cases h' : Relation.ReflTransGen R s0 t <;> simp [h, h']
  · have h1 : Relation.ReflTransGen R s0 s0 := Relation.ReflTransGen.refl
    simp [h1, hn]

/-- No vacuidad: P1 es no vacío si y solo si existe un par admitido con s ≠ t. -/
theorem testable_iff (R : α → α → Prop) :
    (∃ s t, R s t ∧ s ≠ t) ↔ ∃ u : α → ℝ, ¬ IMr R u := by
  constructor
  · rintro ⟨s, t, h, hne⟩
    classical
    refine ⟨fun x => if x = s then (1:ℝ) else 0, fun hu => ?_⟩
    have h1 := hu s t h
    have hts : t ≠ s := fun e => hne e.symm
    norm_num [hts] at h1
  · rintro ⟨u, hu⟩
    by_contra hT
    apply hu
    intro s t h
    by_cases e : s = t
    · subst e; exact le_rfl
    · exact (hT ⟨s, t, h, e⟩).elim

/-- Falsación: un par admitido con un certificado independiente K de descenso refuta P1. -/
theorem falsified_of_K {R K : α → α → Prop} {u : α → ℝ}
    (hK : ∀ s t, K s t → u t < u s) {s t : α} (hR : R s t) (hk : K s t) :
    ¬ IMr R u :=
  fun hu => absurd (hu s t hR) (not_le.2 (hK s t hk))

/-- Protocolo: descriptor J, guarda d, margen ε, pendiente κ y certificado K. -/
structure Protocol (α : Type*) where
  S : GSpec α
  ε : ℝ
  κ : ℝ
  hε : 0 ≤ ε
  hκ : 0 ≤ κ
  K : α → α → Prop

/-- Par admitido con margen: J debe subir más que ε + κ · (caída de d). -/
def mEdge (P : Protocol α) (s t : α) : Prop :=
  P.S.T s t ∧ P.S.J s + P.ε + P.κ * (P.S.d s - P.S.d t) < P.S.J t

/-- Si un artefacto (señal común, débil o fuerte) cumple la cota de contaminación
    ΔJ ≤ ε + κ · (caída de d), el margen lo excluye. -/
theorem mEdge_excludes_artifact (P : Protocol α) {A : α → α → Prop}
    (hA : ∀ s t, A s t → P.S.J t ≤ P.S.J s + P.ε + P.κ * (P.S.d s - P.S.d t)) :
    ∀ s t, A s t → ¬ mEdge P s t := by
  intro s t h hm
  have := hA s t h
  linarith [hm.2]

theorem mEdge_const_scc (P : Protocol α) {u : α → ℝ} (hu : IMr (mEdge P) u) {s t : α}
    (h1 : Relation.ReflTransGen (mEdge P) s t)
    (h2 : Relation.ReflTransGen (mEdge P) t s) : u s = u t :=
  IMr_const_scc hu h1 h2

theorem mEdge_escape (P : Protocol α) {s0 t : α}
    (hn : ¬ Relation.ReflTransGen (mEdge P) s0 t) :
    ∃ u : α → ℝ, IMr (mEdge P) u ∧ u s0 ≠ u t :=
  IMr_escape hn

#print axioms QAudit.testable_iff
#print axioms QAudit.falsified_of_K
#print axioms QAudit.mEdge_excludes_artifact
#print axioms QAudit.mEdge_escape

end QAudit
