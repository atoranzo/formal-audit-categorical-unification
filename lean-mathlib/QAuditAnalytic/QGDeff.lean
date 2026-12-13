import QAuditAnalytic.QGWitnessJ
import QAuditAnalytic.FrontierReal
import QAuditAnalytic.Qmin

open Matrix

namespace QAudit
open QAuditFrontier

noncomputable def zeroSys : GSys 2 :=
  ⟨1, 1, 0, Matrix.PosDef.one, Matrix.PosDef.one, by simp⟩

theorem zeroSys_J_not_pos : ¬ 0 < zeroSys.J := by
  intro hp
  have hconn := (lemmaJ (E := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (P := 1) (A := 0)
    (by norm_num) Matrix.PosDef.one Matrix.PosDef.one).mp hp
  have hbot : supportGraph (0 : Matrix (Fin 2) (Fin 2) ℝ) = ⊥ := by
    ext i j
    simp [supportGraph_adj]
  rw [hbot] at hconn
  have h01 := SimpleGraph.reachable_bot.1 (hconn.preconnected 0 1)
  exact absurd h01 (by decide)

theorem deff_zeroSys : deff zeroSys.P = 2 := by
  show deff (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2
  unfold deff
  norm_num [Matrix.trace_fin_two]

theorem deff_witness : deff witness.P = 242 / 137 := by
  show deff Pw = 242 / 137
  unfold deff
  norm_num [Pw, Matrix.trace_fin_two, Matrix.mul_fin_two]

/-- Clase declarada de intervenciones: deformar los acoplamientos con el ruido E fijo. -/
def FixedNoise (x y : GSys 2) : Prop := x.E = y.E

/-- Con Phi = J y esta clase, el grado d_eff no cumple IM. -/
theorem deff_not_IM : ¬ IM FixedNoise GSys.J (fun x : GSys 2 => deff x.P) := by
  intro h
  have hlt : zeroSys.J < witness.J :=
    lt_of_le_of_lt (not_lt.mp zeroSys_J_not_pos) witness_J_pos
  have h2 : deff zeroSys.P ≤ deff witness.P := h zeroSys witness rfl hlt
  rw [deff_zeroSys, deff_witness] at h2
  norm_num at h2

#print axioms deff_not_IM

end QAudit
