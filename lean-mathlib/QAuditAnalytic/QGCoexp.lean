import QAuditAnalytic.QGUnity

open Matrix

namespace QAudit

variable {n : ℕ}

/-- Familia de coexperiencia del modelo (aspectos = unidades): los conjuntos no vacíos de
unidades que están en una misma componente conexa del grafo de soporte. -/
def GSys.coexp (x : GSys n) : Set (Finset (Fin n)) :=
  {s | s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, (supportGraph x.A).Reachable i j}

theorem GSys.coexp_downward {x : GSys n} {s t : Finset (Fin n)} (hs : s ∈ x.coexp)
    (hts : t ⊆ s) (ht : t.Nonempty) : t ∈ x.coexp :=
  ⟨ht, fun i hi j hj => hs.2 i (hts hi) j (hts hj)⟩

theorem GSys.singleton_mem_coexp (x : GSys n) (i : Fin n) : {i} ∈ x.coexp :=
  ⟨Finset.singleton_nonempty i, by
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst ha
    subst hb
    exact SimpleGraph.Reachable.refl _⟩

/-- Tesis de unidad (UT) en el modelo: todos los aspectos presentes en una sola experiencia. -/
def GSys.UT (x : GSys n) : Prop := Finset.univ ∈ x.coexp

theorem GSys.UT_iff_connected (hn : 0 < n) (x : GSys n) :
    x.UT ↔ (supportGraph x.A).Connected := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.connected_iff]
  constructor
  · intro h
    exact ⟨fun i j => h.2 i (Finset.mem_univ i) j (Finset.mem_univ j), inferInstance⟩
  · rintro ⟨hp, _⟩
    exact ⟨Finset.univ_nonempty, fun i _ j _ => hp i j⟩

/-- ψ: indicador de coexperiencia total. -/
noncomputable def coexpPsi (H : Set (Finset (Fin n))) : ℝ := by
  classical
  exact if Finset.univ ∈ H then 1 else 0

/-- B_ψ: el u de D9 es ψ ∘ 𝔘. -/
theorem GSys.u_eq_psi (hn : 0 < n) (x : GSys n) : x.u = coexpPsi x.coexp := by
  by_cases h : (supportGraph x.A).Connected
  · have h1 : Finset.univ ∈ x.coexp := (GSys.UT_iff_connected hn x).2 h
    rw [GSys.u_eq_one h]
    simp [coexpPsi, h1]
  · have h1 : Finset.univ ∉ x.coexp := fun h' => h ((GSys.UT_iff_connected hn x).1 h')
    rw [GSys.u_eq_zero h]
    simp [coexpPsi, h1]

/-- En Q_G, UT vale exactamente donde J > 0. -/
theorem GSys.UT_iff_J_pos (hn : 2 ≤ n) (x : GSys n) : x.UT ↔ 0 < x.J := by
  rw [GSys.UT_iff_connected (by omega) x]
  exact (lemmaJ_stationary hn x.hE x.hP x.hstat).symm

/-- Degeneración de D9: u es constante sobre J > 0. -/
theorem GSys.u_const_of_J_pos (hn : 2 ≤ n) {x y : GSys n} (hx : 0 < x.J) (hy : 0 < y.J) :
    x.u = y.u := by
  rw [GSys.u_eq_step hn x, GSys.u_eq_step hn y, if_pos hx, if_pos hy]

#print axioms GSys.u_eq_psi
#print axioms GSys.UT_iff_J_pos
#print axioms GSys.u_const_of_J_pos

end QAudit
