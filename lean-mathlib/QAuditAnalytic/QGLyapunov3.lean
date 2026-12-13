import QAuditAnalytic.QGLyapunov2

open Matrix Filter Topology

namespace QAudit

variable {n : ℕ}

/-- Si las entradas de `A ^ k` decaen geométricamente, la serie de Lyapunov es sumable. -/
theorem summable_of_geom_bound {A E : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {K : ℕ} (hA : ∀ k ≥ K, ∀ i j, |(A ^ k) i j| ≤ r ^ k) :
    Summable fun k : ℕ => A ^ k * E * (Aᵀ) ^ k := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
  have key : ∀ k : ℕ, (A ^ k * E * (Aᵀ) ^ k) i j
      = ∑ m, ∑ l, (A ^ k) i l * E l m * (A ^ k) j m := by
    intro k
    simp only [← Matrix.transpose_pow, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
  simp only [key]
  refine summable_sum fun m _ => summable_sum fun l _ => ?_
  have hg : Summable fun k : ℕ => |E l m| * (r ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hr2).mul_left _
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => |E l m| * (r ^ 2) ^ k)
    hg ?_
  refine Filter.eventually_atTop.2 ⟨K, fun k hk => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := hA k hk i l
  have h2 := hA k hk j m
  have h3 : |(A ^ k) i l| * |E l m| ≤ r ^ k * |E l m| :=
    mul_le_mul h1 le_rfl (abs_nonneg _) (pow_nonneg hr0 k)
  have h4 : |(A ^ k) i l| * |E l m| * |(A ^ k) j m| ≤ r ^ k * |E l m| * r ^ k :=
    mul_le_mul h3 h2 (abs_nonneg _) (mul_nonneg (pow_nonneg hr0 k) (abs_nonneg _))
  calc _ ≤ r ^ k * |E l m| * r ^ k := h4
    _ = |E l m| * (r ^ 2) ^ k := by
      rw [← pow_mul, mul_comm 2 k, pow_mul]; ring

#print axioms summable_of_geom_bound

end QAudit
