import QAuditAnalytic.QGGraded

open Matrix

namespace QAudit

variable {n : ℕ}

theorem reachable_invariant {V : Type*} {G : SimpleGraph V} (I : V → Prop)
    (h : ∀ u v, G.Adj u v → (I u ↔ I v)) {u v : V} (hr : G.Reachable u v) : I u ↔ I v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- κ: número de componentes conexas del soporte (unidades de experiencia en el modelo D10). -/
noncomputable def GSys.kappa (x : GSys n) : ℕ :=
  Nat.card (supportGraph x.A).ConnectedComponent

/-- D12: ψ_κ = 1 / κ. -/
noncomputable def GSys.psiK (x : GSys n) : ℝ := 1 / (x.kappa : ℝ)

theorem GSys.psiK_eq_of_kappa_eq {x y : GSys n} (h : x.kappa = y.kappa) : x.psiK = y.psiK := by
  unfold GSys.psiK
  rw [h]

theorem preconnected_iff_sub {V : Type*} (G : SimpleGraph V) :
    G.Preconnected ↔ Subsingleton G.ConnectedComponent := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      induction b using SimpleGraph.ConnectedComponent.ind with
      | h w => exact SimpleGraph.ConnectedComponent.eq.2 (h v w)
  · intro h u v
    exact SimpleGraph.ConnectedComponent.eq.1 (Subsingleton.elim _ _)

theorem GSys.kappa_eq_one_iff (hn : 0 < n) (x : GSys n) :
    x.kappa = 1 ↔ (supportGraph x.A).Connected := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold GSys.kappa
  rw [Nat.card_eq_one_iff_unique, SimpleGraph.connected_iff,
    preconnected_iff_sub]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨h, inferInstance⟩
  · rintro ⟨h, _⟩
    exact ⟨h, ⟨(supportGraph x.A).connectedComponentMk ⟨0, hn⟩⟩⟩

theorem diag3_posDef (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (!![p, 0, 0; 0, q, 0; 0, 0, r] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · have h0 : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx
      funext i
      fin_cases i <;> simp [h.1, h.2.1, h.2.2]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rcases h0 with h | h | h
    · nlinarith [mul_pos hp (mul_self_pos.2 h), mul_nonneg hq.le (mul_self_nonneg (x 1)),
        mul_nonneg hr.le (mul_self_nonneg (x 2))]
    · nlinarith [mul_pos hq (mul_self_pos.2 h), mul_nonneg hp.le (mul_self_nonneg (x 0)),
        mul_nonneg hr.le (mul_self_nonneg (x 2))]
    · nlinarith [mul_pos hr (mul_self_pos.2 h), mul_nonneg hp.le (mul_self_nonneg (x 0)),
        mul_nonneg hq.le (mul_self_nonneg (x 1))]

/-- Tres unidades sin acoplamiento. -/
noncomputable def x3 : GSys 3 := ⟨1, 1, 0, Matrix.PosDef.one, Matrix.PosDef.one, by simp⟩

theorem y3_stationary :
    (!![4 / 3, 0, 0; 0, 4 / 3, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
      = !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0] * !![4 / 3, 0, 0; 0, 4 / 3, 0; 0, 0, 1]
        * (!![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0])ᵀ + 1 := by
  have hT : (!![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
      = !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hT]
  simp only [Matrix.one_fin_three, Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Dos unidades acopladas y una aislada. -/
noncomputable def y3 : GSys 3 :=
  ⟨1, !![4 / 3, 0, 0; 0, 4 / 3, 0; 0, 0, 1], !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, 0],
    Matrix.PosDef.one, diag3_posDef _ _ _ (by norm_num) (by norm_num) (by norm_num),
    y3_stationary⟩

theorem x3_J : x3.J = 0 := by
  have hS : IsBipartition ({2} : Finset (Fin 3)) := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
  exact J_eq_zero_of_noCross (by norm_num) x3.hE x3.hP hS (zero_mem_Bpi _)

theorem y3_J : y3.J = 0 := by
  have hS : IsBipartition ({2} : Finset (Fin 3)) := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
  have hA : y3.A ∈ Bpi ({2} : Finset (Fin 3)) := by
    intro i j hc
    fin_cases i <;> fin_cases j <;> simp [Crosses, y3] at hc ⊢
  exact J_eq_zero_of_noCross (by norm_num) y3.hE y3.hP hS hA

theorem x3_kappa : x3.kappa = 3 := by
  have hadj : ∀ u v, ¬ (supportGraph x3.A).Adj u v := by
    intro u v h
    rw [supportGraph_adj] at h
    simp [x3] at h
  have hb : Function.Bijective
      (fun i : Fin 3 => (supportGraph x3.A).connectedComponentMk i) := by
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

theorem y3_kappa : y3.kappa = 2 := by
  have hadj : ∀ u v, (supportGraph y3.A).Adj u v → (u = 2 ↔ v = 2) := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [supportGraph_adj, y3] at h ⊢
  have h01 : (supportGraph y3.A).Adj 0 1 := by
    rw [supportGraph_adj]
    simp [y3]
  let f : Fin 2 → Fin 3 := ![0, 2]
  have hb : Function.Bijective
      (fun k : Fin 2 => (supportGraph y3.A).connectedComponentMk (f k)) := by
    constructor
    · intro a b h
      have hr := SimpleGraph.ConnectedComponent.eq.1 h
      have key := reachable_invariant (fun v => v = 2) hadj hr
      fin_cases a <;> fin_cases b <;> simp [f] at key ⊢
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        fin_cases v
        · exact ⟨0, rfl⟩
        · exact ⟨0, SimpleGraph.ConnectedComponent.eq.2 h01.reachable⟩
        · exact ⟨1, rfl⟩
  unfold GSys.kappa
  rw [← Nat.card_congr (Equiv.ofBijective _ hb)]
  simp

/-- En Q_G, J no determina el número de unidades. -/
theorem J_not_determines_kappa : ∃ x y : GSys 3, x.J = y.J ∧ x.kappa ≠ y.kappa :=
  ⟨x3, y3, by rw [x3_J, y3_J], by rw [x3_kappa, y3_kappa]; norm_num⟩

/-- S_u para ψ_κ no se cumple con Φ = J. -/
theorem psiK_Su_fails_for_J : ∃ x y : GSys 3, x.J = y.J ∧ x.psiK ≠ y.psiK := by
  refine ⟨x3, y3, by rw [x3_J, y3_J], ?_⟩
  unfold GSys.psiK
  rw [x3_kappa, y3_kappa]
  norm_num

#print axioms GSys.kappa_eq_one_iff
#print axioms J_not_determines_kappa
#print axioms psiK_Su_fails_for_J

end QAudit
