import QAuditAnalytic.LemmaJ

open Matrix Real

namespace QAudit

variable {n : ℕ}

/-- Dimensionalidad efectiva (participation ratio) d_eff(P) = (tr P)^2 / tr(P^2). -/
noncomputable def deff (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (P.trace ^ 2) / (P * P).trace

/-- Invarianza de escala: d_eff(c • P) = d_eff(P) para todo c ≠ 0. -/
theorem deff_scale (P : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0) :
    deff (c • P) = deff P := by
  unfold deff
  have h1 : (c • P).trace = c * P.trace := by
    simp [Matrix.trace_smul]
  have h2 : ((c • P) * (c • P)).trace = c ^ 2 * (P * P).trace := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    ring_nf
    rfl
  rw [h1, h2, mul_pow]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  exact mul_div_mul_left (P.trace ^ 2) ((P * P).trace) hc2

/-- Valor en la identidad: para n ≥ 1, d_eff(1) = n. -/
theorem deff_one (hn : 1 ≤ n) :
    deff (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) := by
  unfold deff
  have htr : (1 : Matrix (Fin n) (Fin n) ℝ).trace = (n : ℝ) := by
    simp [Matrix.trace_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_one, htr, sq, mul_div_cancel_right₀ (n : ℝ) hn0]

/-- No negatividad de tr(P^2) para matrices simétricas reales. -/
theorem trace_mul_self_nonneg_of_symm {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    0 ≤ (P * P).trace := by
  rw [Matrix.trace]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro j _
  have hij : P j i = P i j := by
    have := congrArg (fun M => M i j) hP.eq
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  exact mul_self_nonneg (P i j)

/-- No negatividad de d_eff(P) para matrices simétricas reales. -/
theorem deff_nonneg_of_symm {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    0 ≤ deff P := by
  unfold deff
  exact div_nonneg (sq_nonneg _) (trace_mul_self_nonneg_of_symm hP)

/-- Descriptor producto Φ_Q(E, P, A) = (J(E, P, A), d_eff(P)) de Q_min. -/
noncomputable def PhiQ (E P A : Matrix (Fin n) (Fin n) ℝ) : ℝ × ℝ :=
  (J E P A, deff P)

/-- Orden parcial producto sobre ℝ × ℝ para Φ_Q. -/
def PhiQ_le (x y : ℝ × ℝ) : Prop :=
  x.1 ≤ y.1 ∧ x.2 ≤ y.2

theorem PhiQ_le_refl (x : ℝ × ℝ) : PhiQ_le x x :=
  ⟨le_rfl, le_rfl⟩

theorem PhiQ_le_trans {x y z : ℝ × ℝ} (hxy : PhiQ_le x y) (hyz : PhiQ_le y z) :
    PhiQ_le x z :=
  ⟨le_trans hxy.1 hyz.1, le_trans hxy.2 hyz.2⟩

theorem PhiQ_le_antisymm {x y : ℝ × ℝ} (hxy : PhiQ_le x y) (hyx : PhiQ_le y x) :
    x = y :=
  Prod.ext (le_antisymm hxy.1 hyx.1) (le_antisymm hxy.2 hyx.2)

/-- Si u es monótona respecto a PhiQ_le, entonces es constante sobre pares
    con el mismo descriptor Φ_Q (suficiencia local en la fibra del orden producto). -/
theorem monotone_PhiQ_eq {α : Type*} (desc : α → ℝ × ℝ) (u : α → ℝ)
    (hmono : ∀ s t, PhiQ_le (desc s) (desc t) → u s ≤ u t)
    {s t : α} (heq : desc s = desc t) :
    u s = u t := by
  have h1 : u s ≤ u t := hmono s t (by rw [heq]; exact PhiQ_le_refl _)
  have h2 : u t ≤ u s := hmono t s (by rw [heq]; exact PhiQ_le_refl _)
  exact le_antisymm h1 h2

#print axioms QAudit.deff_scale
#print axioms QAudit.deff_one
#print axioms QAudit.deff_nonneg_of_symm
#print axioms QAudit.PhiQ_le_antisymm
#print axioms QAudit.monotone_PhiQ_eq

end QAudit
