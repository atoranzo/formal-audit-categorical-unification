import QAuditAnalytic.LemmaJ

open Matrix Real

namespace QAudit

variable {n : ℕ}

/-- Un nodo `h` es un *broadcast hub* de fuerza al menos `c` en el soporte no dirigido de `A`
    si para todo `v ≠ h` se cumple `c ^ 2 ≤ A h v ^ 2 + A v h ^ 2`. -/
def IsHubOfStrength (A : Matrix (Fin n) (Fin n) ℝ) (h : Fin n) (c : ℝ) : Prop :=
  ∀ v : Fin n, v ≠ h → c ^ 2 ≤ A h v ^ 2 + A v h ^ 2

/-- Si `h` es un hub de fuerza `c`, toda bipartición `S` tiene peso de corte al menos `c ^ 2`. -/
theorem hub_cutWeight_ge (A : Matrix (Fin n) (Fin n) ℝ) (h : Fin n) (c : ℝ)
    (hhub : IsHubOfStrength A h c) (S : Bipartition n) :
    c ^ 2 ≤ cutWeight A S.1 := by
  have hex : ∃ v : Fin n, v ≠ h ∧ Crosses S.1 h v := by
    by_cases hh : h ∈ S.1
    · obtain ⟨v, hv⟩ := S.2.2
      refine ⟨v, ?_, Or.inl ⟨hh, ?_⟩⟩
      · intro hvh
        subst hvh
        exact (Finset.mem_compl.mp hv) hh
      · exact Finset.mem_compl.mp hv
    · obtain ⟨v, hv⟩ := S.2.1
      refine ⟨v, ?_, Or.inr ⟨hh, hv⟩⟩
      · intro hvh
        subst hvh
        exact hh hv
  obtain ⟨v, hvh, hcross⟩ := hex
  have hcross' : Crosses S.1 v h := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have h1 : A h v ^ 2 ≤ ∑ j : Fin n, Across A S.1 h j ^ 2 := by
    have hmem : v ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ v
    have hle := Finset.single_le_sum (f := fun j => Across A S.1 h j ^ 2)
      (fun j _ => sq_nonneg _) hmem
    simpa [Across, hcross] using hle
  have h2 : A v h ^ 2 ≤ ∑ j : Fin n, Across A S.1 v j ^ 2 := by
    have hmem : h ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ h
    have hle := Finset.single_le_sum (f := fun j => Across A S.1 v j ^ 2)
      (fun j _ => sq_nonneg _) hmem
    simpa [Across, hcross'] using hle
  have hpair :
      (∑ j : Fin n, Across A S.1 h j ^ 2) + (∑ j : Fin n, Across A S.1 v j ^ 2) ≤
        cutWeight A S.1 := by
    unfold cutWeight
    have hsub : ({h, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Fin n => ∑ j : Fin n, Across A S.1 i j ^ 2) hsub
      (fun i _ _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    rw [Finset.sum_pair (Ne.symm hvh)] at hsum
    exact hsum
  linarith [hhub v hvh]

/-- Cota inferior para `wmin A` en presencia de un hub de fuerza `c`. -/
theorem hub_wmin_ge (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (h : Fin n) (c : ℝ)
    (hhub : IsHubOfStrength A h c) :
    c ^ 2 ≤ wmin A := by
  unfold wmin
  haveI : Nonempty (Bipartition n) := by
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      norm_num at this
    refine ⟨⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, ?_⟩⟩
    refine ⟨⟨1, by omega⟩, ?_⟩
    simp [Finset.mem_compl, h0.symm]
  exact le_ciInf (fun S => hub_cutWeight_ge A h c hhub S)

/-- Teorema 37d (cota del hub para `J`): si `A` tiene un hub de fuerza `c`, entonces
    `1/2 * log (1 + c^2 / (e₂ / e₁)) ≤ J E P A`. -/
theorem hub_J_lower (hn : 2 ≤ n) {E P A : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosDef) (hP : P.PosDef) (hstat : P = A * P * Aᵀ + E)
    {e₁ e₂ : ℝ} (he₁ : 0 < e₁)
    (hE₁ : (E - e₁ • 1).PosSemidef) (hE₂ : (e₂ • 1 - E).PosSemidef)
    (h : Fin n) (c : ℝ) (hhub : IsHubOfStrength A h c) :
    1 / 2 * Real.log (1 + c ^ 2 / (e₂ / e₁)) ≤ J E P A := by
  have he₂ : 0 < e₂ := lt_of_lt_of_le he₁ (le_of_loewner_bounds hn hE₁ hE₂)
  have hratio : 0 < e₂ / e₁ := div_pos he₂ he₁
  have hw : c ^ 2 ≤ wmin A := hub_wmin_ge hn A h c hhub
  have harg : 1 + c ^ 2 / (e₂ / e₁) ≤ 1 + wmin A / (e₂ / e₁) := by
    gcongr
  have hpos : 0 < 1 + c ^ 2 / (e₂ / e₁) := by
    positivity
  have hlog : Real.log (1 + c ^ 2 / (e₂ / e₁)) ≤ Real.log (1 + wmin A / (e₂ / e₁)) :=
    Real.log_le_log hpos harg
  have hsand := sandwich_lower hn hE hP hstat he₁ hE₁ hE₂
  linarith

#print axioms hub_cutWeight_ge
#print axioms hub_wmin_ge
#print axioms hub_J_lower

end QAudit
