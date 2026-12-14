import Mathlib
import QAuditAnalytic.QGKappa
import QAuditAnalytic.QGRecode2
import QAuditAnalytic.QGRecode3

open Matrix

namespace QAudit

variable (m : ℕ)

theorem fin_one_ne_zero : (1 : Fin (m + 2)) ≠ 0 := by simp

noncomputable def ga : Fin (m + 2) → ℝ := fun i => if i = 0 then 1 / 2 else 1 / 4
noncomputable def gp : Fin (m + 2) → ℝ := fun i => (1 - ga m i ^ 2)⁻¹

theorem gp_stat_entry (i : Fin (m + 2)) : gp m i = ga m i * gp m i * ga m i + 1 := by
  unfold gp ga
  split_ifs <;> norm_num

theorem gp_pos (i : Fin (m + 2)) : 0 < gp m i := by
  unfold gp ga
  split_ifs <;> norm_num

theorem gstat : Matrix.diagonal (gp m)
    = Matrix.diagonal (ga m) * Matrix.diagonal (gp m) * (Matrix.diagonal (ga m))ᵀ + 1 := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_add]
  congr 1
  funext i
  exact gp_stat_entry m i

noncomputable def gSys : GSys (m + 2) :=
  ⟨1, Matrix.diagonal (gp m), Matrix.diagonal (ga m), Matrix.PosDef.one,
    Matrix.posDef_diagonal_iff.mpr (fun i => gp_pos m i), gstat m⟩

def e01 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem e01_sq : e01 m * e01 m = 0 := by
  have h10 := fin_one_ne_zero m
  ext i j
  simp only [Matrix.mul_apply, e01, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : i = 0 ∧ k = 1
  · have : ¬ (k = 0 ∧ j = 1) := fun h => h10 (h1.2.symm.trans h.1)
    simp [this]
  · simp [h1]

theorem g_Ti_mul_T : (1 - e01 m) * (1 + e01 m) = 1 := by
  have h := e01_sq m
  calc (1 - e01 m) * (1 + e01 m) = 1 - e01 m * e01 m := by noncomm_ring
    _ = 1 := by rw [h]; simp

theorem e01_mul_diag (d : Fin (m + 2) → ℝ) :
    e01 m * Matrix.diagonal d = d 1 • e01 m := by
  ext i j
  simp only [Matrix.mul_diagonal, e01, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = 0 ∧ j = 1
  · obtain ⟨h0, rfl⟩ := h
    simp [h0]
  · simp [h]

theorem diag_mul_e01 (d : Fin (m + 2) → ℝ) :
    Matrix.diagonal d * e01 m = d 0 • e01 m := by
  ext i j
  simp only [Matrix.diagonal_mul, e01, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = 0 ∧ j = 1
  · obtain ⟨rfl, h1⟩ := h
    simp [h1]
  · simp [h]

theorem g_conj :
    (1 + e01 m) * Matrix.diagonal (ga m) * (1 - e01 m)
      = Matrix.diagonal (ga m) + (ga m 1 - ga m 0) • e01 m := by
  have hee := e01_sq m
  have h1 := e01_mul_diag m (ga m)
  have h2 := diag_mul_e01 m (ga m)
  calc (1 + e01 m) * Matrix.diagonal (ga m) * (1 - e01 m)
      = Matrix.diagonal (ga m) + e01 m * Matrix.diagonal (ga m)
        - Matrix.diagonal (ga m) * e01 m
        - e01 m * Matrix.diagonal (ga m) * e01 m := by noncomm_ring
    _ = Matrix.diagonal (ga m) + (ga m 1 - ga m 0) • e01 m := by
      rw [h1, h2, smul_mul_assoc, hee]
      module

theorem g_entry_ne : ((1 + e01 m) * Matrix.diagonal (ga m) * (1 - e01 m)) 0 1 ≠ 0 := by
  have h10 := fin_one_ne_zero m
  rw [g_conj]
  have hne : ga m 1 - ga m 0 ≠ 0 := by
    unfold ga
    simp [h10]
    norm_num
  simpa [Matrix.diagonal_apply, e01, h10.symm] using hne

theorem gSys_kappa : (gSys m).kappa = m + 2 := by
  unfold GSys.kappa
  have hb : supportGraph (gSys m).A = ⊥ := by
    ext i j
    rw [supportGraph_adj]
    simp only [SimpleGraph.bot_adj, iff_false]
    rintro ⟨hij, h | h⟩
    · exact h (Matrix.diagonal_apply_ne _ hij)
    · exact h (Matrix.diagonal_apply_ne _ hij.symm)
  rw [hb]
  have hbij : Function.Bijective ((⊥ : SimpleGraph (Fin (m + 2))).connectedComponentMk) := by
    constructor
    · intro a b h
      exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp h)
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij]
  simp [Nat.card_eq_fintype_card]

theorem gSys_recode_kappa_lt :
    (GSys.recode (1 + e01 m) (1 - e01 m) (g_Ti_mul_T m) (gSys m)).kappa < m + 2 := by
  unfold GSys.kappa
  have hadj : (supportGraph
      (GSys.recode (1 + e01 m) (1 - e01 m) (g_Ti_mul_T m) (gSys m)).A).Adj 0 1 := by
    rw [supportGraph_adj]
    exact ⟨(fin_one_ne_zero m).symm, Or.inl (g_entry_ne m)⟩
  generalize supportGraph
      (GSys.recode (1 + e01 m) (1 - e01 m) (g_Ti_mul_T m) (gSys m)).A = G at hadj ⊢
  have hsurj : Function.Surjective
      (fun j : Fin (m + 1) => G.connectedComponentMk j.succ) := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      induction v using Fin.cases with
      | zero =>
        refine ⟨0, ?_⟩
        show G.connectedComponentMk (Fin.succ 0) = G.connectedComponentMk 0
        have hs : (Fin.succ (0 : Fin (m + 1))) = (1 : Fin (m + 2)) := by simp
        rw [hs]
        exact SimpleGraph.ConnectedComponent.eq.2 hadj.symm.reachable
      | succ j => exact ⟨j, rfl⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  have hcard : Nat.card (Fin (m + 1)) = m + 1 := by simp [Nat.card_eq_fintype_card]
  omega

/-- Para todo n ≥ 2 hay un sistema estacionario con κ = n cuyo recodificado invertible
tiene κ < n. -/
theorem stationary_recoding_kappa_general :
    ∃ x : GSys (m + 2), ∃ T Ti : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, ∃ h2 : Ti * T = 1,
      x.kappa = m + 2 ∧ (GSys.recode T Ti h2 x).kappa < m + 2 :=
  ⟨gSys m, 1 + e01 m, 1 - e01 m, g_Ti_mul_T m, gSys_kappa m, gSys_recode_kappa_lt m⟩

#print axioms stationary_recoding_kappa_general

end QAudit
