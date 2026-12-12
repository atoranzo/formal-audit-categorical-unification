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

end QFEP
