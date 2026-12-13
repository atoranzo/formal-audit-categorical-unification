import QAuditAnalytic.QGObs

open Matrix

namespace QAudit

variable {n : ℕ}

theorem frac_bounds (t : ℝ) : 0 ≤ |t| / (1 + |t|) ∧ |t| / (1 + |t|) < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [abs_nonneg t]

/-- D14: Phi_Q de la especificación Q_spec: banda por número de unidades, integración J dentro de la banda. -/
noncomputable def GSys.PhiSpec (x : GSys n) : ℝ := |x.J| / (1 + |x.J|) - (x.kappa : ℝ)

theorem GSys.kappa_permute (σ : Equiv.Perm (Fin n)) (x : GSys n) :
    (x.permute σ).kappa = x.kappa := by
  let e : (supportGraph (x.permute σ).A) ≃g (supportGraph x.A) :=
    { toEquiv := σ
      map_rel_iff' := by
        intro a b
        simp [supportGraph_adj, GSys.permute] }
  exact Nat.card_congr e.connectedComponentEquiv

theorem GSys.PhiSpec_respects_iso {x y : GSys n} (h : x.Iso y) : x.PhiSpec = y.PhiSpec := by
  obtain ⟨σ, rfl⟩ := h
  unfold GSys.PhiSpec
  rw [GSys.J_permute, GSys.kappa_permute]

theorem GSys.kappa_pos (hn : 0 < n) (x : GSys n) : 0 < x.kappa := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (supportGraph x.A).ConnectedComponent :=
    ⟨(supportGraph x.A).connectedComponentMk ⟨0, hn⟩⟩
  haveI : Finite (supportGraph x.A).ConnectedComponent :=
    Finite.of_surjective (fun v : Fin n => (supportGraph x.A).connectedComponentMk v)
      (fun c => by
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h v => exact ⟨v, rfl⟩)
  unfold GSys.kappa
  exact Nat.card_pos

theorem GSys.kappa_eq_of_PhiSpec_eq {x y : GSys n} (h : x.PhiSpec = y.PhiSpec) :
    x.kappa = y.kappa := by
  obtain ⟨a0, a1⟩ := frac_bounds x.J
  obtain ⟨b0, b1⟩ := frac_bounds y.J
  unfold GSys.PhiSpec at h
  have h1 : x.kappa < y.kappa + 1 := by
    exact_mod_cast (show (x.kappa : ℝ) < (y.kappa : ℝ) + 1 by linarith)
  have h2 : y.kappa < x.kappa + 1 := by
    exact_mod_cast (show (y.kappa : ℝ) < (x.kappa : ℝ) + 1 by linarith)
  omega

theorem GSys.kappa_le_of_PhiSpec_lt {x y : GSys n} (h : x.PhiSpec < y.PhiSpec) :
    y.kappa ≤ x.kappa := by
  by_contra hc
  push_neg at hc
  have h1 : (x.kappa : ℝ) + 1 ≤ (y.kappa : ℝ) := by
    exact_mod_cast Nat.add_one_le_iff.mpr hc
  obtain ⟨a0, a1⟩ := frac_bounds x.J
  obtain ⟨b0, b1⟩ := frac_bounds y.J
  unfold GSys.PhiSpec at h
  linarith

/-- S_u para psi_kappa con Phi_Q de la especificación. -/
theorem GSys.psiK_Su {x y : GSys n} (h : x.PhiSpec = y.PhiSpec) : x.psiK = y.psiK :=
  GSys.psiK_eq_of_kappa_eq (GSys.kappa_eq_of_PhiSpec_eq h)

/-- Cláusula de orden B para psi_kappa con Phi_Q de la especificación. -/
theorem GSys.psiK_order (hn : 0 < n) {x y : GSys n} (h : x.PhiSpec < y.PhiSpec) :
    x.psiK ≤ y.psiK := by
  have hk := GSys.kappa_le_of_PhiSpec_lt h
  have hpos := GSys.kappa_pos hn y
  unfold GSys.psiK
  have h1 : (y.kappa : ℝ) ≤ (x.kappa : ℝ) := by exact_mod_cast hk
  have h2 : (0 : ℝ) < (y.kappa : ℝ) := by exact_mod_cast hpos
  exact one_div_le_one_div_of_le h2 h1

/-- A9-U (S_u y B) para psi_kappa en Q_G con Phi_Q de la especificación. -/
theorem GSys.A9U (hn : 0 < n) :
    (∀ x y : GSys n, x.PhiSpec = y.PhiSpec → x.psiK = y.psiK) ∧
    (∀ x y : GSys n, x.PhiSpec < y.PhiSpec → x.psiK ≤ y.psiK) :=
  ⟨fun _ _ h => GSys.psiK_Su h, fun _ _ h => GSys.psiK_order hn h⟩

/-- Phi_Q de la especificación se calcula desde los observables (P, A P). -/
theorem GSys.PhiSpec_of_obs {x y : GSys n} (hP : x.P = y.P) (hL : x.lagCov = y.lagCov) :
    x.PhiSpec = y.PhiSpec := by
  have hA := GSys.A_eq_of_obs hP hL
  have hE : x.E = y.E := by
    have ex : x.E = x.P - x.A * x.P * x.Aᵀ := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact x.hstat.symm
    have ey : y.E = y.P - y.A * y.P * y.Aᵀ := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact y.hstat.symm
    rw [ex, ey, hP, hA]
  have hJ : x.J = y.J := by
    unfold GSys.J
    rw [hE, hP, hA]
  have hk := GSys.kappa_eq_of_A_eq hA
  unfold GSys.PhiSpec
  rw [hJ, hk]

/-- psi_kappa no es constante: la propiedad A9-U no es trivial. -/
theorem psiK_nonconstant : ∃ x y : GSys 3, x.psiK ≠ y.psiK := by
  obtain ⟨x, y, _, h⟩ := psiK_Su_fails_for_J
  exact ⟨x, y, h⟩

#print axioms GSys.PhiSpec_respects_iso
#print axioms GSys.A9U
#print axioms GSys.PhiSpec_of_obs

end QAudit
