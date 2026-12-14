import Mathlib
import QAuditAnalytic.QGPredict

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Matrix

namespace QAudit

noncomputable def Eeps (a ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - a ^ 2 - ε ^ 2, -2 * a * ε; -2 * a * ε, 1 - a ^ 2 - ε ^ 2]

noncomputable def Qm : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
noncomputable def Qmi : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]

theorem Qmi_mul : Qmi * Qm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Qmi, Qm, Matrix.mul_apply, Fin.sum_univ_two]

theorem Eeps_eq (a ε : ℝ) :
    Eeps a ε = Qm * Matrix.diagonal ![(1 - (a + ε) ^ 2) / 2, (1 - (a - ε) ^ 2) / 2] * Qmᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Eeps, Qm, Matrix.diagonal_apply] <;> ring

theorem Eeps_posDef (a ε : ℝ) (h1 : |a + ε| < 1) (h2 : |a - ε| < 1) :
    (Eeps a ε).PosDef := by
  have hu : 0 < 1 - (a + ε) ^ 2 := by
    have := abs_lt.mp h1
    nlinarith [this.1, this.2]
  have hv : 0 < 1 - (a - ε) ^ 2 := by
    have := abs_lt.mp h2
    nlinarith [this.1, this.2]
  have hD : (Matrix.diagonal ![(1 - (a + ε) ^ 2) / 2, (1 - (a - ε) ^ 2) / 2]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · first
        | (show 0 < (1 - (a + ε) ^ 2) / 2; linarith)
        | simpa using hu
    · first
        | (show 0 < (1 - (a - ε) ^ 2) / 2; linarith)
        | simpa using hv
  rw [Eeps_eq]
  exact recode_posDef Qmi_mul hD

theorem Eeps_stat (a ε : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = Aeps a ε * 1 * (Aeps a ε)ᵀ + Eeps a ε := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Aeps, Eeps, Matrix.one_apply] <;> ring

noncomputable def sysEps (a ε : ℝ) (h1 : |a + ε| < 1) (h2 : |a - ε| < 1) : GSys 2 :=
  ⟨Eeps a ε, 1, Aeps a ε, Eeps_posDef a ε h1 h2, Matrix.PosDef.one, Eeps_stat a ε⟩

theorem sysEps_kappa_ne (a : ℝ) {ε : ℝ} (h1 : |a + ε| < 1) (h2 : |a - ε| < 1) (hε : ε ≠ 0) :
    (sysEps a ε h1 h2).kappa = 1 := by
  rw [GSys.kappa_eq_kappaA]
  exact kappaA_Aeps_ne a hε

theorem sysEps_kappa_zero (a : ℝ) (h1 : |a + 0| < 1) (h2 : |a - 0| < 1) :
    (sysEps a 0 h1 h2).kappa = 2 := by
  rw [GSys.kappa_eq_kappaA]
  exact kappaA_Aeps_zero a

/-- Versión estacionaria del escalón: para |a| < 1 y todo ε ≠ 0 pequeño hay un sistema
estacionario con A = Aeps a ε y κ = 1, y en ε = 0 hay uno con κ = 2. -/
theorem weak_coupling_stationary (a : ℝ) (ha : |a| < 1) :
    ∃ δ > 0, (∀ ε : ℝ, ε ≠ 0 → |ε| < δ → ∃ x : GSys 2, x.A = Aeps a ε ∧ x.kappa = 1) ∧
      ∃ x0 : GSys 2, x0.A = Aeps a 0 ∧ x0.kappa = 2 := by
  refine ⟨1 - |a|, by linarith, ?_, ?_⟩
  · intro ε hε hlt
    have h1 : |a + ε| < 1 := abs_lt.mpr
      ⟨by linarith [neg_abs_le a, neg_abs_le ε, le_abs_self a, le_abs_self ε],
       by linarith [neg_abs_le a, neg_abs_le ε, le_abs_self a, le_abs_self ε]⟩
    have h2 : |a - ε| < 1 := abs_lt.mpr
      ⟨by linarith [neg_abs_le a, neg_abs_le ε, le_abs_self a, le_abs_self ε],
       by linarith [neg_abs_le a, neg_abs_le ε, le_abs_self a, le_abs_self ε]⟩
    exact ⟨sysEps a ε h1 h2, rfl, sysEps_kappa_ne a h1 h2 hε⟩
  · have h1 : |a + 0| < 1 := by simpa using ha
    have h2 : |a - 0| < 1 := by simpa using ha
    exact ⟨sysEps a 0 h1 h2, rfl, sysEps_kappa_zero a h1 h2⟩

#print axioms Eeps_posDef
#print axioms Eeps_stat
#print axioms weak_coupling_stationary

end QAudit
