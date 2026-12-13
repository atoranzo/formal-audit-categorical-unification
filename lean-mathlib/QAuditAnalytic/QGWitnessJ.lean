import QAuditAnalytic.QGWitness

open Matrix

namespace QAudit

theorem Aw_adj : (supportGraph Aw).Adj 0 1 := by
  rw [supportGraph_adj]
  refine ⟨by decide, Or.inl ?_⟩
  norm_num [Aw]

theorem Aw_connected : (supportGraph Aw).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨0⟩⟩
  intro u v
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact Aw_adj.reachable
  · exact Aw_adj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- El testigo de D6 tiene J > 0 (lema J, soporte conexo). -/
theorem witness_J_pos : 0 < witness.J :=
  (lemmaJ (E := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (P := Pw) (A := Aw) (by norm_num)
    Matrix.PosDef.one Pw_posDef).mpr Aw_connected

#print axioms witness_J_pos

end QAudit
