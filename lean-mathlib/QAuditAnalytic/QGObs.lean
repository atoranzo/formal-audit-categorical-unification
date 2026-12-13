import QAuditAnalytic.QGKappa

open Matrix

namespace QAudit

variable {n : ℕ}

/-- Covarianza con retardo 1: E[x_{t+1} x_tᵀ] = A P. -/
noncomputable def GSys.lagCov (x : GSys n) : Matrix (Fin n) (Fin n) ℝ := x.A * x.P

theorem GSys.A_eq_lagCov_mul_inv (x : GSys n) : x.A = x.lagCov * x.P⁻¹ := by
  have hdet : IsUnit x.P.det := isUnit_iff_ne_zero.2 (ne_of_gt x.hP.det_pos)
  unfold GSys.lagCov
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

theorem GSys.A_eq_of_obs {x y : GSys n} (hP : x.P = y.P) (hL : x.lagCov = y.lagCov) :
    x.A = y.A := by
  rw [x.A_eq_lagCov_mul_inv, y.A_eq_lagCov_mul_inv, hP, hL]

theorem GSys.kappa_eq_of_A_eq {x y : GSys n} (h : x.A = y.A) : x.kappa = y.kappa := by
  unfold GSys.kappa
  rw [h]

/-- S_u para psi_kappa con el descriptor observable (P, A P). -/
theorem GSys.psiK_eq_of_obs {x y : GSys n} (hP : x.P = y.P) (hL : x.lagCov = y.lagCov) :
    x.psiK = y.psiK :=
  GSys.psiK_eq_of_kappa_eq (GSys.kappa_eq_of_A_eq (GSys.A_eq_of_obs hP hL))

theorem posDef_diag2_obs (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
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

/-- Dos unidades sin acoplamiento, P = 1. -/
noncomputable def x2 : GSys 2 := ⟨1, 1, 0, Matrix.PosDef.one, Matrix.PosDef.one, by simp⟩

theorem y2_stationary :
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
      = !![0, 1 / 2; 1 / 2, 0] * 1 * (!![0, 1 / 2; 1 / 2, 0])ᵀ + !![3 / 4, 0; 0, 3 / 4] := by
  have hT : (!![0, 1 / 2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![0, 1 / 2; 1 / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hT, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Dos unidades acopladas, misma P = 1. -/
noncomputable def y2 : GSys 2 :=
  ⟨!![3 / 4, 0; 0, 3 / 4], 1, !![0, 1 / 2; 1 / 2, 0],
    posDef_diag2_obs _ _ (by norm_num) (by norm_num), Matrix.PosDef.one, y2_stationary⟩

theorem x2_kappa : x2.kappa = 2 := by
  have hadj : ∀ u v, ¬ (supportGraph x2.A).Adj u v := by
    intro u v h
    rw [supportGraph_adj] at h
    simp [x2] at h
  have hb : Function.Bijective
      (fun i : Fin 2 => (supportGraph x2.A).connectedComponentMk i) := by
    constructor
    · intro i j h
      have hr := SimpleGraph.ConnectedComponent.eq.1 h
      have := reachable_invariant (fun v => v = i) (fun u v hu => absurd hu (hadj u v)) hr
      exact (this.1 rfl).symm
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  unfold GSys.kappa
  rw [← Nat.card_congr (Equiv.ofBijective _ hb)]
  simp

theorem y2_kappa : y2.kappa = 1 := by
  have h01 : (supportGraph y2.A).Adj 0 1 := by
    rw [supportGraph_adj]
    simp [y2]
  have pre : (supportGraph y2.A).Preconnected := by
    intro u v
    fin_cases u <;> fin_cases v <;>
      first
      | exact SimpleGraph.Reachable.refl _
      | exact h01.reachable
      | exact h01.symm.reachable
  exact (GSys.kappa_eq_one_iff (by norm_num) y2).2
    ((SimpleGraph.connected_iff _).2 ⟨pre, ⟨0⟩⟩)

/-- La covarianza simultánea no determina el número de unidades. -/
theorem zeroLag_not_determines_kappa :
    ∃ x y : GSys 2, x.P = y.P ∧ x.kappa ≠ y.kappa :=
  ⟨x2, y2, rfl, by rw [x2_kappa, y2_kappa]; norm_num⟩

#print axioms GSys.psiK_eq_of_obs
#print axioms zeroLag_not_determines_kappa

end QAudit
