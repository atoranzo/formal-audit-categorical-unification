import QAuditAnalytic.QGWitness
import QAuditAnalytic.QGTensor

open Matrix

namespace QAudit

variable {n : ℕ}

theorem GSys.permute_permute (σ τ : Equiv.Perm (Fin n)) (x : GSys n) :
    (x.permute σ).permute τ = x.permute (σ * τ) := rfl

theorem GSys.permute_one (x : GSys n) : x.permute 1 = x := rfl

theorem GSys.iso_refl (x : GSys n) : x.Iso x := ⟨1, (GSys.permute_one x).symm⟩

theorem GSys.iso_symm {x y : GSys n} (h : x.Iso y) : y.Iso x := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  rw [GSys.permute_permute, mul_inv_cancel, GSys.permute_one]

theorem GSys.iso_trans {x y z : GSys n} (h1 : x.Iso y) (h2 : y.Iso z) : x.Iso z := by
  obtain ⟨σ, hσ⟩ := h1
  obtain ⟨τ, hτ⟩ := h2
  exact ⟨σ * τ, by rw [hτ, hσ, GSys.permute_permute]⟩

theorem diag2_posDef (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (!![p, 0; 0, q] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · have h0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx
      funext i
      fin_cases i <;> simp [h.1, h.2]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rcases h0 with h | h
    · nlinarith [mul_pos hp (mul_self_pos.2 h), mul_nonneg hq.le (mul_self_nonneg (x 1))]
    · nlinarith [mul_pos hq (mul_self_pos.2 h), mul_nonneg hp.le (mul_self_nonneg (x 0))]

theorem dsys_stationary (a b : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
      = !![a, 0; 0, b] * 1 * (!![a, 0; 0, b])ᵀ + !![1 - a ^ 2, 0; 0, 1 - b ^ 2] := by
  have hT : (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![a, 0; 0, b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hT]
  simp only [Matrix.one_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Sistema desacoplado de dos unidades: `A = diag(a, b)`, `P = 1`, `E = 1 - A Aᵀ`. -/
noncomputable def dsys (a b : ℝ) (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) : GSys 2 :=
  ⟨!![1 - a ^ 2, 0; 0, 1 - b ^ 2], 1, !![a, 0; 0, b],
    diag2_posDef _ _ (by linarith) (by linarith), Matrix.PosDef.one, dsys_stationary a b⟩

theorem dsys_J (a b : ℝ) (ha : a ^ 2 < 1) (hb : b ^ 2 < 1) : (dsys a b ha hb).J = 0 := by
  have hS : IsBipartition ({0} : Finset (Fin 2)) := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  have hA : (dsys a b ha hb).A ∈ Bpi ({0} : Finset (Fin 2)) := by
    intro i j hc
    fin_cases i <;> fin_cases j <;> simp [Crosses, dsys] at hc ⊢
  exact J_eq_zero_of_noCross (by norm_num) (dsys a b ha hb).hE (dsys a b ha hb).hP hS hA

noncomputable def xHalf : GSys 2 := dsys (1 / 2) (1 / 2) (by norm_num) (by norm_num)
noncomputable def yQuarter : GSys 2 := dsys (1 / 2) (1 / 4) (by norm_num) (by norm_num)

theorem xHalf_permute_A (σ : Equiv.Perm (Fin 2)) : (xHalf.permute σ).A 1 1 = 1 / 2 := by
  have hk : ∀ k : Fin 2, (!![(1 / 2 : ℝ), 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) k k = 1 / 2 := by
    intro k; fin_cases k <;> simp
  exact hk (σ 1)

theorem yQuarter_A : yQuarter.A 1 1 = 1 / 4 := by
  show (!![(1 / 2 : ℝ), 0; 0, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 / 4
  simp

/-- En Q_G el núcleo de J es estrictamente mayor que el isomorfismo por permutación. -/
theorem J_ker_ne_iso : ∃ x y : GSys 2, x.J = y.J ∧ ¬ x.Iso y := by
  refine ⟨xHalf, yQuarter, ?_, ?_⟩
  · exact (dsys_J _ _ _ _).trans (dsys_J _ _ _ _).symm
  · rintro ⟨σ, h⟩
    have e1 : yQuarter.A 1 1 = (xHalf.permute σ).A 1 1 :=
      congrArg (fun z : GSys 2 => z.A 1 1) h
    rw [yQuarter_A, xHalf_permute_A] at e1
    norm_num at e1

/-- S_u no se deduce, en Q_G, de la admisibilidad y la invarianza por isomorfismo:
hay un `u` constante en las clases de isomorfismo con `J` igual y `u` distinto. -/
theorem Su_not_forced_by_iso :
    ∃ (x y : GSys 2) (u : GSys 2 → ℝ),
      (∀ s t, s.Iso t → u s = u t) ∧ x.J = y.J ∧ u x ≠ u y := by
  classical
  obtain ⟨x, y, hJ, hn⟩ := J_ker_ne_iso
  refine ⟨x, y, fun s => if x.Iso s then 1 else 0, ?_, hJ, ?_⟩
  · intro s t hst
    have this : x.Iso s ↔ x.Iso t :=
      ⟨fun h => GSys.iso_trans h hst, fun h => GSys.iso_trans h (GSys.iso_symm hst)⟩
    by_cases h : x.Iso s
    · have h' := this.1 h
      simp [h, h']
    · have h' : ¬ x.Iso t := fun h2 => h (this.2 h2)
      simp [h, h']
  · simp [GSys.iso_refl x, hn]

#print axioms J_ker_ne_iso
#print axioms Su_not_forced_by_iso

end QAudit
