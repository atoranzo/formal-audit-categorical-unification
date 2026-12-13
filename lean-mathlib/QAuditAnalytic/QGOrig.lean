import QAuditAnalytic.QGMain

namespace QAudit

/-- Cierre condicional de A9-U (S_u y B) para una teoría abstracta con grado psi_kappa.
H1: u = 1/kappa con kappa >= 1. H2: Phi segrega por número de unidades (condición (ii) de SEG). -/
theorem orig_A9U_of_band {D : Type*} (Φ u : D → ℝ) (κ : D → ℕ)
    (hκ : ∀ s, 0 < κ s) (hu : ∀ s, u s = 1 / (κ s : ℝ))
    (hband : ∀ s, -(κ s : ℝ) ≤ Φ s ∧ Φ s < -(κ s : ℝ) + 1) :
    (∀ s t, Φ s = Φ t → u s = u t) ∧ (∀ s t, Φ s < Φ t → u s ≤ u t) := by
  constructor
  · intro s t h
    obtain ⟨a0, a1⟩ := hband s
    obtain ⟨b0, b1⟩ := hband t
    have h1 : κ s < κ t + 1 := by
      exact_mod_cast (show (κ s : ℝ) < (κ t : ℝ) + 1 by linarith)
    have h2 : κ t < κ s + 1 := by
      exact_mod_cast (show (κ t : ℝ) < (κ s : ℝ) + 1 by linarith)
    have hk : κ s = κ t := by omega
    rw [hu s, hu t, hk]
  · intro s t h
    obtain ⟨a0, a1⟩ := hband s
    obtain ⟨b0, b1⟩ := hband t
    have hk : κ t ≤ κ s := by
      by_contra hc
      push_neg at hc
      have h1 : (κ s : ℝ) + 1 ≤ (κ t : ℝ) := by
        exact_mod_cast Nat.add_one_le_iff.mpr hc
      linarith
    rw [hu s, hu t]
    have h1 : (κ t : ℝ) ≤ (κ s : ℝ) := by exact_mod_cast hk
    have h2 : (0 : ℝ) < (κ t : ℝ) := by exact_mod_cast hκ t
    exact one_div_le_one_div_of_le h2 h1

#print axioms orig_A9U_of_band

end QAudit
