import Mathlib
import QAuditAnalytic.QGRecode6

set_option linter.unnecessarySeqFocus false

open Matrix

namespace QAudit

variable {n : ℕ}

noncomputable def kappaA (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Nat.card (supportGraph A).ConnectedComponent

theorem GSys.kappa_eq_kappaA (x : GSys n) : x.kappa = kappaA x.A := rfl

theorem cc_mk_surj (A : Matrix (Fin n) (Fin n) ℝ) :
    Function.Surjective (supportGraph A).connectedComponentMk := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨v, rfl⟩

theorem kappaA_le (A : Matrix (Fin n) (Fin n) ℝ) : kappaA A ≤ n := by
  have := Nat.card_le_card_of_surjective _ (cc_mk_surj A)
  have h2 : Nat.card (Fin n) = n := by simp
  unfold kappaA
  omega

theorem kappaA_pos (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) : 0 < kappaA A := by
  unfold kappaA
  haveI : Nonempty (supportGraph A).ConnectedComponent :=
    ⟨(supportGraph A).connectedComponentMk ⟨0, hn⟩⟩
  haveI : Finite (supportGraph A).ConnectedComponent := Finite.of_surjective _ (cc_mk_surj A)
  exact Nat.card_pos

theorem recode_recode_A (x : GSys n) {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1) :
    (GSys.recode Ti T (Matrix.mul_eq_one_comm.mp h2) (GSys.recode T Ti h2 x)).A = x.A := by
  show Ti * (T * x.A * Ti) * T = x.A
  calc Ti * (T * x.A * Ti) * T = (Ti * T) * x.A * (Ti * T) := by simp only [Matrix.mul_assoc]
    _ = x.A := by rw [h2]; simp

theorem kappa_both_directions (m : ℕ) :
    ∃ y : GSys (m + 2), ∃ S Si : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, ∃ h : Si * S = 1,
      y.kappa < m + 2 ∧ (GSys.recode S Si h y).kappa = m + 2 := by
  obtain ⟨x, T, Ti, h2, hx, hy⟩ := stationary_recoding_kappa_general m
  refine ⟨GSys.recode T Ti h2 x, Ti, T, Matrix.mul_eq_one_comm.mp h2, hy, ?_⟩
  rw [GSys.kappa_eq_kappaA, recode_recode_A, ← GSys.kappa_eq_kappaA]
  exact hx

noncomputable def kappaMin (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  sInf {k | ∃ T Ti : Matrix (Fin n) (Fin n) ℝ, Ti * T = 1 ∧ kappaA (T * A * Ti) = k}

theorem kappaMin_le (A : Matrix (Fin n) (Fin n) ℝ) : kappaMin A ≤ kappaA A :=
  Nat.sInf_le (show kappaA A ∈ {k | ∃ T Ti : Matrix (Fin n) (Fin n) ℝ,
      Ti * T = 1 ∧ kappaA (T * A * Ti) = k} from ⟨1, 1, by simp, by simp⟩)

theorem kappaMin_recode {T Ti : Matrix (Fin n) (Fin n) ℝ} (h2 : Ti * T = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) : kappaMin (T * A * Ti) = kappaMin A := by
  have h3 : T * Ti = 1 := Matrix.mul_eq_one_comm.mp h2
  unfold kappaMin
  congr 1
  ext k
  constructor
  · rintro ⟨S, Si, hS, hk⟩
    refine ⟨S * T, Ti * Si, ?_, ?_⟩
    · calc Ti * Si * (S * T) = Ti * (Si * S) * T := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hS]; simp [h2]
    · rw [← hk]; congr 1; simp only [Matrix.mul_assoc]
  · rintro ⟨R, Ri, hR, hk⟩
    refine ⟨R * Ti, T * Ri, ?_, ?_⟩
    · calc T * Ri * (R * Ti) = T * (Ri * R) * Ti := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR]; simp [h3]
    · rw [← hk]; congr 1
      calc R * Ti * (T * A * Ti) * (T * Ri)
          = R * (Ti * T) * A * (Ti * T) * Ri := by simp only [Matrix.mul_assoc]
        _ = R * A * Ri := by rw [h2]; simp

#print axioms kappaA_le
#print axioms kappaA_pos
#print axioms kappa_both_directions
#print axioms kappaMin_recode
#print axioms kappaMin_le

end QAudit
