import Mathlib
import QAuditAnalytic.QGKappa
import QAuditAnalytic.QGRecode2

set_option linter.unnecessarySeqFocus false

open Matrix

namespace QAudit

/-- El grafo de soporte de `LemmaJ` y el de `QGRecode` tienen la misma adyacencia. -/
theorem supportGraph_eq_recSupport (A : Matrix (Fin n) (Fin n) ℝ) :
    supportGraph A = recSupport A := by
  ext i j
  rw [supportGraph_adj]
  exact Iff.rfl

theorem stA_graph_bot : recSupport stA = ⊥ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [recSupport, stA]

theorem stSys_kappa : stSys.kappa = 2 := by
  unfold GSys.kappa
  have hb : supportGraph stSys.A = ⊥ := by
    rw [supportGraph_eq_recSupport]
    exact stA_graph_bot
  rw [hb]
  have hbij : Function.Bijective ((⊥ : SimpleGraph (Fin 2)).connectedComponentMk) := by
    constructor
    · intro a b h
      exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp h)
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij]
  simp [Nat.card_eq_fintype_card]

theorem stSys_recode_kappa :
    (GSys.recode recT recTi recTi_mul_recT stSys).kappa = 1 := by
  rw [GSys.kappa_eq_one_iff (by norm_num), supportGraph_eq_recSupport]
  exact stA_conj_connected

/-- Versión con κ: un sistema estacionario de 2 unidades con κ = 2 cuyo recodificado
invertible tiene κ = 1. -/
theorem stationary_recoding_kappa :
    ∃ x : GSys 2, ∃ T Ti : Matrix (Fin 2) (Fin 2) ℝ, ∃ h2 : Ti * T = 1,
      x.kappa = 2 ∧ (GSys.recode T Ti h2 x).kappa = 1 :=
  ⟨stSys, recT, recTi, recTi_mul_recT, stSys_kappa, stSys_recode_kappa⟩

/-- Y el grado de unidad ψ_κ = 1/κ pasa de 1/2 a 1. -/
theorem stationary_recoding_psiK :
    ∃ x : GSys 2, ∃ T Ti : Matrix (Fin 2) (Fin 2) ℝ, ∃ h2 : Ti * T = 1,
      x.psiK = 1 / 2 ∧ (GSys.recode T Ti h2 x).psiK = 1 := by
  refine ⟨stSys, recT, recTi, recTi_mul_recT, ?_, ?_⟩
  · simp [GSys.psiK, stSys_kappa]
  · simp [GSys.psiK, stSys_recode_kappa]

#print axioms stSys_kappa
#print axioms stationary_recoding_kappa
#print axioms stationary_recoding_psiK

end QAudit
