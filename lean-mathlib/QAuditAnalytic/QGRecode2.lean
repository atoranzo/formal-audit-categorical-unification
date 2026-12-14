import Mathlib
import QAuditAnalytic.QGAdmissible
import QAuditAnalytic.QGRecode

set_option linter.unnecessarySeqFocus false

namespace QAudit

open Matrix

variable {n : ℕ}

lemma recode_mulVec_inj {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1) :
    Function.Injective T.mulVec := by
  intro x y h
  have := congrArg Ti.mulVec h
  simpa [Matrix.mulVec_mulVec, h2] using this

lemma recode_vecMul_inj {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1) :
    Function.Injective (fun v : Fin n → ℝ => v ᵥ* T) := by
  intro x y h
  have h3 : T * Ti = 1 := Matrix.mul_eq_one_comm.mp h2
  have h' := congrArg (fun v => v ᵥ* Ti) h
  simpa [Matrix.vecMul_vecMul, h3] using h'

lemma recode_posDef {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : (T * M * Tᵀ).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.mul_mul_conjTranspose_same (recode_vecMul_inj h2)

lemma recode_stationary {T Ti : Matrix (Fin n) (Fin n) ℝ}
    (h2 : Ti * T = 1) {E P A : Matrix (Fin n) (Fin n) ℝ} (hs : P = A * P * Aᵀ + E) :
    T * P * Tᵀ = (T * A * Ti) * (T * P * Tᵀ) * (T * A * Ti)ᵀ + T * E * Tᵀ := by
  have hTT : Tᵀ * Tiᵀ = 1 := by
    rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have key : (T * A * Ti) * (T * P * Tᵀ) * (T * A * Ti)ᵀ = T * (A * P * Aᵀ) * Tᵀ := by
    have e : (T * A * Ti) * (T * P * Tᵀ) * (T * A * Ti)ᵀ
        = T * A * (Ti * T) * P * (Tᵀ * Tiᵀ) * Aᵀ * Tᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, h2, hTT]
    simp [Matrix.mul_assoc]
  rw [key]
  calc T * P * Tᵀ = T * (A * P * Aᵀ + E) * Tᵀ := by rw [← hs]
    _ = T * (A * P * Aᵀ) * Tᵀ + T * E * Tᵀ := by rw [Matrix.mul_add, Matrix.add_mul]

/-- Sistema recodificado por una matriz invertible T. -/
def GSys.recode (T Ti : Matrix (Fin n) (Fin n) ℝ) (h2 : Ti * T = 1) (x : GSys n) :
    GSys n :=
  ⟨T * x.E * Tᵀ, T * x.P * Tᵀ, T * x.A * Ti,
    recode_posDef h2 x.hE, recode_posDef h2 x.hP, recode_stationary h2 x.hstat⟩

/-- La covarianza retardada se transforma por congruencia. -/
theorem recode_lagCov {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1)
    (x : GSys n) :
    (T * x.A * Ti) * (T * x.P * Tᵀ) = T * (x.A * x.P) * Tᵀ := by
  have e : (T * x.A * Ti) * (T * x.P * Tᵀ) = T * x.A * (Ti * T) * x.P * Tᵀ := by
    simp [Matrix.mul_assoc]
  rw [e, h2]
  simp [Matrix.mul_assoc]

/-- El escalado diagonal por factores no nulos no cambia el grafo de soporte. -/
theorem recSupport_diag_conj (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    recSupport (Matrix.diagonal d * A * Matrix.diagonal (fun i => (d i)⁻¹))
      = recSupport A := by
  have hent : ∀ i j, (Matrix.diagonal d * A * Matrix.diagonal (fun i => (d i)⁻¹)) i j
      = d i * A i j * (d j)⁻¹ := by
    intro i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ext i j
  simp only [recSupport, hent]
  simp [hd i, hd j]

theorem connected_diag_conj_iff (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (recSupport (Matrix.diagonal d * A * Matrix.diagonal (fun i => (d i)⁻¹))).Connected
      ↔ (recSupport A).Connected := by
  rw [recSupport_diag_conj d hd A]

/-! ### Contraejemplo estacionario: A = diag(1/2, 1/4), E = I, P = diag(4/3, 16/15). -/

noncomputable def stA : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 0; 0, 1/4]
noncomputable def stP : Matrix (Fin 2) (Fin 2) ℝ := !![4/3, 0; 0, 16/15]

theorem stA_transpose : stAᵀ = stA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stA]

theorem stP_stat : stP = stA * stP * stAᵀ + 1 := by
  rw [stA_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [stA, stP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem stP_posDef : stP.PosDef := by
  have e : stP = Matrix.diagonal ![(4/3 : ℝ), 16/15] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stP, Matrix.diagonal]
  rw [e]
  exact Matrix.posDef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)

noncomputable def stSys : GSys 2 := ⟨1, stP, stA, Matrix.PosDef.one, stP_posDef, stP_stat⟩

theorem recTi_mul_recT : recTi * recT = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [recT, recTi, Matrix.mul_apply, Fin.sum_univ_two]

theorem stA_conj_eq : recT * stA * recTi = !![1/2, -1/4; 0, 1/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [recT, stA, recTi, Matrix.mul_apply, Fin.sum_univ_two]

theorem stA_not_connected : ¬ (recSupport stA).Connected := by
  intro h
  have h01 := h.preconnected 0 1
  have hb : recSupport stA = ⊥ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [recSupport, stA]
  rw [hb] at h01
  simp at h01

theorem stA_conj_connected : (recSupport (recT * stA * recTi)).Connected := by
  rw [stA_conj_eq]
  have hadj : (recSupport !![(1/2 : ℝ), -1/4; 0, 1/4]).Adj 0 1 := by
    simp [recSupport]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable

/-- Existe un sistema estacionario (E, P, A) de 2 unidades cuyo soporte es disconexo y cuyo
recodificado por una matriz invertible tiene soporte conexo. -/
theorem stationary_recoding_changes_support :
    ∃ x : GSys 2, ∃ T Ti : Matrix (Fin 2) (Fin 2) ℝ, ∃ h2 : Ti * T = 1,
      ¬ (recSupport x.A).Connected ∧ (recSupport (GSys.recode T Ti h2 x).A).Connected :=
  ⟨stSys, recT, recTi, recTi_mul_recT, stA_not_connected, stA_conj_connected⟩

#print axioms stationary_recoding_changes_support

#print axioms GSys.recode
#print axioms recode_lagCov
#print axioms recSupport_diag_conj
#print axioms connected_diag_conj_iff

end QAudit
