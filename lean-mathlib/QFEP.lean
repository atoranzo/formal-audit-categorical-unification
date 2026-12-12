import Mathlib

/-!
# Q / FEP: lemas discretos sobre la energia libre variacional
Caso: espacio de causas ocultas finito, dato s fijo.
  prior ψ = p(ψ),  lik ψ = p(s | ψ),  q ψ = q(ψ).
Estado: compila (Lean + Mathlib locales).
-/

open Finset Real

namespace QFEP

variable {Ψ : Type*} [Fintype Ψ]

noncomputable def KL (q p : Ψ → ℝ) : ℝ := ∑ i, q i * Real.log (q i / p i)

noncomputable def accuracy (q lik : Ψ → ℝ) : ℝ := ∑ i, q i * Real.log (lik i)

noncomputable def F (q prior lik : Ψ → ℝ) : ℝ :=
  ∑ i, q i * (Real.log (q i) - Real.log (prior i * lik i))

noncomputable def Z (prior lik : Ψ → ℝ) : ℝ := ∑ i, prior i * lik i

noncomputable def post (prior lik : Ψ → ℝ) (i : Ψ) : ℝ := prior i * lik i / Z prior lik

/-- Prop. 1: F = complejidad - precision. -/
theorem F_eq_complexity_sub_accuracy (q prior lik : Ψ → ℝ)
    (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < prior i) (hl : ∀ i, 0 < lik i) :
    F q prior lik = KL q prior - accuracy q lik := by
  unfold F KL accuracy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_mul (ne_of_gt (hp i)) (ne_of_gt (hl i)),
      Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hp i))]
  ring

/-- Gibbs: KL >= 0 para distribuciones positivas normalizadas. -/
theorem KL_nonneg (q r : Ψ → ℝ) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (hq1 : ∑ i, q i = 1) (hr1 : ∑ i, r i = 1) : 0 ≤ KL q r := by
  have h : ∀ i, q i - r i ≤ q i * Real.log (q i / r i) := by
    intro i
    have hx : 0 < r i / q i := div_pos (hr i) (hq i)
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (ne_of_gt (hr i)) (ne_of_gt (hq i))] at h1
    rw [Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hr i))]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hq i))
    have hq0 : q i ≠ 0 := ne_of_gt (hq i)
    have e : q i * (r i / q i - 1) = r i - q i := by
      field_simp
    rw [e] at h2
    nlinarith [h2]
  have hs : ∑ i, (q i - r i) ≤ KL q r := Finset.sum_le_sum (fun i _ => h i)
  have h0 : ∑ i, (q i - r i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, hr1]; ring
  linarith

/-- Prop. 2: F = KL(q || posterior) - log Z   (-log Z = surprisal). -/
theorem F_eq_KL_post_sub_logZ (q prior lik : Ψ → ℝ)
    (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < prior i) (hl : ∀ i, 0 < lik i)
    (hZ : 0 < Z prior lik) (hq1 : ∑ i, q i = 1) :
    F q prior lik = KL q (post prior lik) - Real.log (Z prior lik) := by
  have hpl : ∀ i, 0 < prior i * lik i := fun i => mul_pos (hp i) (hl i)
  have hpo : ∀ i, 0 < post prior lik i := fun i => div_pos (hpl i) hZ
  have key : ∀ i, q i * (Real.log (q i) - Real.log (prior i * lik i))
      = q i * Real.log (q i / post prior lik i) - q i * Real.log (Z prior lik) := by
    intro i
    have hlogpost : Real.log (post prior lik i)
        = Real.log (prior i * lik i) - Real.log (Z prior lik) := by
      unfold post
      exact Real.log_div (ne_of_gt (hpl i)) (ne_of_gt hZ)
    rw [Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hpo i)), hlogpost]
    ring
  calc F q prior lik
      = ∑ i, (q i * Real.log (q i / post prior lik i) - q i * Real.log (Z prior lik)) := by
        unfold F; exact Finset.sum_congr rfl (fun i _ => key i)
    _ = KL q (post prior lik) - (∑ i, q i) * Real.log (Z prior lik) := by
        unfold KL; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = KL q (post prior lik) - Real.log (Z prior lik) := by rw [hq1, one_mul]

/-- Corolario: F >= -log Z. -/
theorem surprisal_bound (q prior lik : Ψ → ℝ)
    (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < prior i) (hl : ∀ i, 0 < lik i)
    (hZ : 0 < Z prior lik) (hq1 : ∑ i, q i = 1) (hpost1 : ∑ i, post prior lik i = 1) :
    -Real.log (Z prior lik) ≤ F q prior lik := by
  have hpo : ∀ i, 0 < post prior lik i := fun i => div_pos (mul_pos (hp i) (hl i)) hZ
  have := KL_nonneg q (post prior lik) hq hpo hq1 hpost1
  rw [F_eq_KL_post_sub_logZ q prior lik hq hp hl hZ hq1]
  linarith

/-! ## Hipotesis puente B1 (NO teorema) -/

structure BridgeB1 (Ψ : Type*) [Fintype Ψ] where
  I        : (Ψ → ℝ) → ℝ
  u        : (Ψ → ℝ) → ℝ
  drgSubj  : (Ψ → ℝ) → ℝ
  h        : ℝ → ℝ
  g        : ℝ → ℝ
  hMono    : Monotone h
  gMono    : Monotone g
  u_eq     : ∀ q, u q = h (I q)
  drg_eq   : ∀ (prior : Ψ → ℝ) q, drgSubj q = g (KL q prior)

theorem KL_self (q : Ψ → ℝ) (hq : ∀ i, 0 < q i) : KL q q = 0 := by
  unfold KL
  apply Finset.sum_eq_zero
  intro i _
  rw [div_self (ne_of_gt (hq i)), Real.log_one, mul_zero]


/-- Gibbs puntual. -/
theorem gibbs_pt (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hx : 0 < b / a := div_pos hb ha
  have h1 := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at h1
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt ha)
  have e : a * (b / a - 1) = b - a := by
    field_simp
  rw [e] at h2
  nlinarith [h2]

/-- Gibbs puntual estricto. -/
theorem gibbs_pt_strict (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hx : 0 < b / a := div_pos hb ha
  have hne1 : b / a ≠ 1 := by
    intro h1
    exact hab ((div_eq_one_iff_eq ha0).mp h1).symm
  have h1 := Real.log_lt_sub_one_of_pos hx hne1
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at h1
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
  have h2 := mul_lt_mul_of_pos_left h1 ha
  have e : a * (b / a - 1) = b - a := by
    field_simp
  rw [e] at h2
  nlinarith [h2]

/-- KL = 0 implica q = r. -/
theorem eq_of_KL_eq_zero (q r : Ψ → ℝ) (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
    (hq1 : ∑ i, q i = 1) (hr1 : ∑ i, r i = 1) (h0 : KL q r = 0) : q = r := by
  by_contra hne
  have hex : ∃ j, q j ≠ r j := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hlt : ∑ i, (q i - r i) < KL q r := by
    apply Finset.sum_lt_sum
    · intro i _
      exact gibbs_pt (q i) (r i) (hq i) (hr i)
    · exact ⟨j, Finset.mem_univ j, gibbs_pt_strict (q j) (r j) (hq j) (hr j) hj⟩
  have hs : ∑ i, (q i - r i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, hr1]; ring
  linarith

/-- La posterior esta normalizada. -/
theorem post_sum (prior lik : Ψ → ℝ) (hZ : 0 < Z prior lik) :
    ∑ i, post prior lik i = 1 := by
  unfold post
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hZ)

/-- Prop. 3: F = -log Z  <->  q = posterior exacta. -/
theorem F_eq_surprisal_iff (q prior lik : Ψ → ℝ)
    (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < prior i) (hl : ∀ i, 0 < lik i)
    (hZ : 0 < Z prior lik) (hq1 : ∑ i, q i = 1) :
    F q prior lik = -Real.log (Z prior lik) ↔ q = post prior lik := by
  have hpo : ∀ i, 0 < post prior lik i := fun i => div_pos (mul_pos (hp i) (hl i)) hZ
  have hps := post_sum prior lik hZ
  rw [F_eq_KL_post_sub_logZ q prior lik hq hp hl hZ hq1]
  constructor
  · intro h
    have hKL : KL q (post prior lik) = 0 := by linarith
    exact eq_of_KL_eq_zero q _ hq hpo hq1 hps hKL
  · intro h
    have hKL : KL q (post prior lik) = 0 := by
      rw [h]; exact KL_self _ hpo
    linarith


/-! ## Integracion: informacion mutua bipartita I(q) = KL(q || qA ⊗ qB) -/
section Integration
set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

noncomputable def marginalA (q : A × B → ℝ) (a : A) : ℝ := ∑ b, q (a, b)
noncomputable def marginalB (q : A × B → ℝ) (b : B) : ℝ := ∑ a, q (a, b)
noncomputable def prodDist (q : A × B → ℝ) : A × B → ℝ :=
  fun x => marginalA q x.1 * marginalB q x.2

/-- Medida de integracion (candidato, caso bipartito). -/
noncomputable def MI (q : A × B → ℝ) : ℝ := KL q (prodDist q)

theorem marginalA_pos (q : A × B → ℝ) (hq : ∀ x, 0 < q x) (a : A) :
    0 < marginalA q a :=
  Finset.sum_pos (fun b _ => hq (a, b)) Finset.univ_nonempty

theorem marginalB_pos (q : A × B → ℝ) (hq : ∀ x, 0 < q x) (b : B) :
    0 < marginalB q b :=
  Finset.sum_pos (fun a _ => hq (a, b)) Finset.univ_nonempty

theorem prodDist_pos (q : A × B → ℝ) (hq : ∀ x, 0 < q x) :
    ∀ x, 0 < prodDist q x :=
  fun x => mul_pos (marginalA_pos q hq x.1) (marginalB_pos q hq x.2)

theorem marginalA_sum (q : A × B → ℝ) (hq1 : ∑ x, q x = 1) :
    ∑ a, marginalA q a = 1 := by
  unfold marginalA
  rw [← Fintype.sum_prod_type (f := fun x : A × B => q x)]
  exact hq1

theorem marginalB_sum (q : A × B → ℝ) (hq1 : ∑ x, q x = 1) :
    ∑ b, marginalB q b = 1 := by
  unfold marginalB
  rw [← Fintype.sum_prod_type_right (f := fun x : A × B => q x)]
  exact hq1

theorem prodDist_sum (q : A × B → ℝ) (hq1 : ∑ x, q x = 1) :
    ∑ x, prodDist q x = 1 := by
  unfold prodDist
  rw [Fintype.sum_prod_type]
  have hA := marginalA_sum q hq1
  have hB := marginalB_sum q hq1
  calc ∑ a, ∑ b, marginalA q (a, b).1 * marginalB q (a, b).2
      = ∑ a, marginalA q a * ∑ b, marginalB q b := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
    _ = (∑ a, marginalA q a) * ∑ b, marginalB q b := by rw [Finset.sum_mul]
    _ = 1 := by rw [hA, hB, one_mul]

/-- I(q) >= 0. -/
theorem MI_nonneg (q : A × B → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) :
    0 ≤ MI q :=
  KL_nonneg q (prodDist q) hq (prodDist_pos q hq) hq1 (prodDist_sum q hq1)

/-- I(q) = 0  <->  q factoriza como producto de marginales. -/
theorem MI_eq_zero_iff (q : A × B → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) :
    MI q = 0 ↔ q = prodDist q := by
  constructor
  · intro h
    exact eq_of_KL_eq_zero q (prodDist q) hq (prodDist_pos q hq) hq1
      (prodDist_sum q hq1) h
  · intro h
    unfold MI
    calc KL q (prodDist q) = KL q q := by rw [← h]
      _ = 0 := KL_self q hq

/-- Puente B1 sobre I (HIPOTESIS: u = h(I), h monotona). -/
structure BridgeB1MI (A B : Type*) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] where
  u      : (A × B → ℝ) → ℝ
  h      : ℝ → ℝ
  hMono  : Monotone h
  u_eq   : ∀ q, u q = h (MI q)

/-- Condicional: bajo B1, toda unidad >= la de un sistema factorizado. -/
theorem B1_lower_bound (br : BridgeB1MI A B) (q : A × B → ℝ)
    (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) : br.h 0 ≤ br.u q := by
  rw [br.u_eq]
  exact br.hMono (MI_nonneg q hq hq1)

/-- Condicional: bajo B1, un modelo factorizado tiene unidad base h(0). -/
theorem B1_factorized (br : BridgeB1MI A B) (q : A × B → ℝ)
    (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) (hfac : q = prodDist q) :
    br.u q = br.h 0 := by
  rw [br.u_eq, (MI_eq_zero_iff q hq hq1).mpr hfac]


/-! ## Contraejemplo: F minima con integracion nula -/

/-- Si q factoriza como f(a)·g(b) con f, g normalizadas, entonces q = prodDist q (I = 0). -/
theorem factorized_prod (f : A → ℝ) (g : B → ℝ)
    (hf1 : ∑ a, f a = 1) (hg1 : ∑ b, g b = 1)
    (q : A × B → ℝ) (hfg : ∀ x, q x = f x.1 * g x.2) : q = prodDist q := by
  funext x
  obtain ⟨a, b⟩ := x
  have hA : marginalA q a = f a := by
    unfold marginalA
    simp only [hfg]
    rw [← Finset.mul_sum, hg1, mul_one]
  have hB : marginalB q b = g b := by
    unfold marginalB
    simp only [hfg]
    rw [← Finset.sum_mul, hf1, one_mul]
  simp only [prodDist, hA, hB]
  exact hfg (a, b)

/-- Z factoriza si prior y lik factorizan. -/
theorem Z_factorizes (prior lik : A × B → ℝ) (pa la : A → ℝ) (pb lb : B → ℝ)
    (hprior : ∀ x, prior x = pa x.1 * pb x.2) (hlik : ∀ x, lik x = la x.1 * lb x.2) :
    Z prior lik = (∑ a, pa a * la a) * ∑ b, pb b * lb b := by
  unfold Z
  rw [Fintype.sum_prod_type]
  calc ∑ a, ∑ b, prior (a, b) * lik (a, b)
      = ∑ a, (pa a * la a) * ∑ b, pb b * lb b := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp only [hprior, hlik]
        ring
    _ = (∑ a, pa a * la a) * ∑ b, pb b * lb b := by rw [Finset.sum_mul]

/-- La posterior factoriza si prior y lik factorizan. -/
theorem post_factorizes (prior lik : A × B → ℝ) (pa la : A → ℝ) (pb lb : B → ℝ)
    (hprior : ∀ x, prior x = pa x.1 * pb x.2) (hlik : ∀ x, lik x = la x.1 * lb x.2) :
    ∀ x, post prior lik x
      = (pa x.1 * la x.1 / ∑ a, pa a * la a) * (pb x.2 * lb x.2 / ∑ b, pb b * lb b) := by
  rintro ⟨a, b⟩
  unfold post
  rw [Z_factorizes prior lik pa la pb lb hprior hlik, hprior, hlik, div_mul_div_comm]
  congr 1
  ring

/-- CONTRAEJEMPLO: con prior y verosimilitud factorizadas, q = posterior alcanza el
    minimo F = -log Z y, a la vez, I = 0. F minima NO implica integracion. -/
theorem F_min_not_integrated (prior lik : A × B → ℝ) (pa la : A → ℝ) (pb lb : B → ℝ)
    (hpa : ∀ a, 0 < pa a) (hla : ∀ a, 0 < la a)
    (hpb : ∀ b, 0 < pb b) (hlb : ∀ b, 0 < lb b)
    (hprior : ∀ x, prior x = pa x.1 * pb x.2) (hlik : ∀ x, lik x = la x.1 * lb x.2) :
    F (post prior lik) prior lik = -Real.log (Z prior lik) ∧ MI (post prior lik) = 0 := by
  have hpr : ∀ x, 0 < prior x := fun x => by
    rw [hprior]; exact mul_pos (hpa _) (hpb _)
  have hli : ∀ x, 0 < lik x := fun x => by
    rw [hlik]; exact mul_pos (hla _) (hlb _)
  have hZ : 0 < Z prior lik :=
    Finset.sum_pos (fun x _ => mul_pos (hpr x) (hli x)) Finset.univ_nonempty
  have hpo : ∀ x, 0 < post prior lik x :=
    fun x => div_pos (mul_pos (hpr x) (hli x)) hZ
  have hps := post_sum prior lik hZ
  have hZA : 0 < ∑ a, pa a * la a :=
    Finset.sum_pos (fun a _ => mul_pos (hpa a) (hla a)) Finset.univ_nonempty
  have hZB : 0 < ∑ b, pb b * lb b :=
    Finset.sum_pos (fun b _ => mul_pos (hpb b) (hlb b)) Finset.univ_nonempty
  have hf1 : ∑ a, (pa a * la a / ∑ a', pa a' * la a') = 1 := by
    rw [← Finset.sum_div]; exact div_self (ne_of_gt hZA)
  have hg1 : ∑ b, (pb b * lb b / ∑ b', pb b' * lb b') = 1 := by
    rw [← Finset.sum_div]; exact div_self (ne_of_gt hZB)
  constructor
  · exact (F_eq_surprisal_iff (post prior lik) prior lik hpo hpr hli hZ hps).mpr rfl
  · exact (MI_eq_zero_iff _ hpo hps).mpr
      (factorized_prod _ _ hf1 hg1 _ (post_factorizes prior lik pa la pb lb hprior hlik))

end Integration


/-! ## Correlacion total de n bloques (caso discreto) -/
section TotalCorrelation

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]

/-- Marginal del bloque i. -/
noncomputable def marg (q : (∀ j, X j) → ℝ) (i : ι) (x : X i) : ℝ :=
  ∑ y : (∀ j, X j), if y i = x then q y else 0

/-- Producto de marginales. -/
noncomputable def prodN (q : (∀ j, X j) → ℝ) : (∀ j, X j) → ℝ :=
  fun y => ∏ i, marg q i (y i)

/-- Correlacion total: TC(q) = KL(q || producto de marginales). -/
noncomputable def TC (q : (∀ j, X j) → ℝ) : ℝ := KL q (prodN q)

theorem marg_pos (q : (∀ j, X j) → ℝ) (hq : ∀ y, 0 < q y) (i : ι) (x : X i) :
    0 < marg q i x := by
  unfold marg
  set y0 : ∀ j, X j := Function.update (fun j => Classical.arbitrary (X j)) i x with hy0def
  have hy0 : y0 i = x := by simp [hy0def]
  apply Finset.sum_pos'
  · intro y _
    by_cases h : y i = x <;> simp [h, (hq y).le]
  · exact ⟨y0, Finset.mem_univ _, by rw [if_pos hy0]; exact hq y0⟩

theorem marg_sum (q : (∀ j, X j) → ℝ) (hq1 : ∑ y, q y = 1) (i : ι) :
    ∑ x, marg q i x = 1 := by
  unfold marg
  rw [Finset.sum_comm]
  have : ∀ y : (∀ j, X j), (∑ x : X i, if y i = x then q y else 0) = q y := by
    intro y; simp
  simp only [this]
  exact hq1

theorem prodN_pos (q : (∀ j, X j) → ℝ) (hq : ∀ y, 0 < q y) :
    ∀ y, 0 < prodN q y :=
  fun y => Finset.prod_pos (fun i _ => marg_pos q hq i (y i))

theorem prodN_sum (q : (∀ j, X j) → ℝ) (hq1 : ∑ y, q y = 1) :
    ∑ y, prodN q y = 1 := by
  have h := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (X i)))
    (fun i x => marg q i x)
  rw [Fintype.piFinset_univ] at h
  unfold prodN
  rw [← h]
  simp [marg_sum q hq1]

theorem TC_nonneg (q : (∀ j, X j) → ℝ) (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) :
    0 ≤ TC q :=
  KL_nonneg q (prodN q) hq (prodN_pos q hq) hq1 (prodN_sum q hq1)

/-- TC = 0  <->  q es producto de sus marginales (todos los bloques independientes). -/
theorem TC_eq_zero_iff (q : (∀ j, X j) → ℝ) (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) :
    TC q = 0 ↔ q = prodN q := by
  constructor
  · intro h
    exact eq_of_KL_eq_zero q (prodN q) hq (prodN_pos q hq) hq1 (prodN_sum q hq1) h
  · intro h
    unfold TC
    calc KL q (prodN q) = KL q q := by rw [← h]
      _ = 0 := KL_self q hq

/-- Puente B1 sobre TC (HIPOTESIS: u = h(TC), h monotona). -/
structure BridgeB1TC (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Nonempty (X i)] where
  u      : ((∀ j, X j) → ℝ) → ℝ
  h      : ℝ → ℝ
  hMono  : Monotone h
  u_eq   : ∀ q, u q = h (TC q)

theorem B1TC_lower_bound (br : BridgeB1TC X) (q : (∀ j, X j) → ℝ)
    (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) : br.h 0 ≤ br.u q := by
  rw [br.u_eq]
  exact br.hMono (TC_nonneg q hq hq1)

end TotalCorrelation


/-! ## Correlacion total de n bloques (caso continuo, via klDiv de Mathlib) -/
section TotalCorrelationContinuous

variable {ι : Type*} [Fintype ι]
variable {E : ι → Type*} [∀ i, MeasurableSpace (E i)]

/-- Producto de las marginales de μ. -/
noncomputable def margProd (μ : MeasureTheory.Measure (∀ i, E i)) :
    MeasureTheory.Measure (∀ i, E i) :=
  MeasureTheory.Measure.pi (fun i => μ.map (fun x : (∀ j, E j) => x i))

/-- Correlacion total continua, con valores en ℝ≥0∞ (∞ = dependencia singular). -/
noncomputable def TCc (μ : MeasureTheory.Measure (∀ i, E i)) : ENNReal :=
  InformationTheory.klDiv μ (margProd μ)

/-- TCc = 0  <->  μ es el producto de sus marginales. -/
theorem TCc_eq_zero_iff (μ : MeasureTheory.Measure (∀ i, E i))
    [MeasureTheory.IsProbabilityMeasure μ] :
    TCc μ = 0 ↔ μ = margProd μ := by
  haveI : ∀ i, MeasureTheory.IsProbabilityMeasure (μ.map (fun x : (∀ j, E j) => x i)) :=
    fun i => MeasureTheory.Measure.isProbabilityMeasure_map
      (measurable_pi_apply i).aemeasurable
  haveI : MeasureTheory.IsProbabilityMeasure (margProd μ) := by
    unfold margProd; infer_instance
  unfold TCc
  exact InformationTheory.klDiv_eq_zero_iff

/-- Puente B1 continuo (HIPOTESIS): u = h(TCc), h monotona desde ℝ≥0∞. -/
structure BridgeB1TCc (E : ι → Type*) [∀ i, MeasurableSpace (E i)] where
  u      : MeasureTheory.Measure (∀ i, E i) → ℝ
  h      : ENNReal → ℝ
  hMono  : Monotone h
  u_eq   : ∀ μ, u μ = h (TCc μ)

/-- Condicional: bajo B1, la unidad nunca baja de la de un sistema desacoplado. -/
theorem B1TCc_lower_bound (br : BridgeB1TCc E)
    (μ : MeasureTheory.Measure (∀ i, E i)) : br.h 0 ≤ br.u μ := by
  rw [br.u_eq]
  exact br.hMono (zero_le _)

end TotalCorrelationContinuous

end QFEP
