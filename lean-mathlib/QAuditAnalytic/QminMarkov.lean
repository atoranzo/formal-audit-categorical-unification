import QAuditAnalytic.QminProtocol

namespace QAudit

variable {α : Type*}

/-- Par admitido: intervención declarada, J sube más que ε y ambos estados pasan el certificado M. -/
def kEdge (S : GSpec α) (ε : ℝ) (M : α → Prop) (s t : α) : Prop :=
  S.T s t ∧ S.J s + ε < S.J t ∧ M s ∧ M t

/-- Menos pares admitidos implica P1 más débil. -/
theorem IMr_mono_rel {R R' : α → α → Prop} (hsub : ∀ s t, R' s t → R s t)
    {u : α → ℝ} (h : IMr R u) : IMr R' u :=
  fun s t h' => h s t (hsub s t h')

/-- Un par donde algún estado falla el certificado no se admite. -/
theorem kEdge_excludes_nonMarkov (S : GSpec α) (ε : ℝ) (M : α → Prop) {A : α → α → Prop}
    (hA : ∀ s t, A s t → ¬ M s ∨ ¬ M t) : ∀ s t, A s t → ¬ kEdge S ε M s t := by
  intro s t h hk
  rcases hA s t h with h1 | h1
  · exact h1 hk.2.2.1
  · exact h1 hk.2.2.2

#print axioms QAudit.IMr_mono_rel
#print axioms QAudit.kEdge_excludes_nonMarkov

end QAudit
