import QAuditAnalytic.QGLyapunov5
import QAuditAnalytic.QGStable

open Matrix

namespace QAudit

variable {n : ℕ}

theorem exists_eigvec_of_mem_spectrum (M : Matrix (Fin n) (Fin n) ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hμ
  refine ⟨v, hv0, ?_⟩
  have h1 : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - M) *ᵥ v = μ • v - M *ᵥ v := by
    rw [Matrix.sub_mulVec]
    simp [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h1] at hv
  exact (sub_eq_zero.1 hv).symm

theorem mapMatrix_mulVec_re (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) (i : Fin n) :
    (((algebraMap ℝ ℂ).mapMatrix M *ᵥ v) i).re = (M *ᵥ (fun j => (v j).re)) i := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, RingHom.mapMatrix_apply]

theorem mapMatrix_mulVec_im (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) (i : Fin n) :
    (((algebraMap ℝ ℂ).mapMatrix M *ᵥ v) i).im = (M *ᵥ (fun j => (v j).im)) i := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, RingHom.mapMatrix_apply]

/-- Forma de Lyapunov implica espectro complejo de `Aᵀ` en el disco unidad abierto. -/
theorem spectrum_lt_one_of_lyapunov {A E P : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosDef)
    (hP : P.PosDef) (hstat : P = A * P * Aᵀ + E) :
    ∀ μ ∈ spectrum ℂ ((algebraMap ℝ ℂ).mapMatrix Aᵀ), ‖μ‖ < 1 := by
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_mem_spectrum _ hμ
  have hev : ∀ i, (((algebraMap ℝ ℂ).mapMatrix Aᵀ *ᵥ v) i) = μ * v i := fun i => by
    have := congrFun hv i
    simpa using this
  have hxy : (fun j => (v j).re) ≠ 0 ∨ (fun j => (v j).im) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv0
    funext i
    exact Complex.ext (by simpa using congrFun h.1 i) (by simpa using congrFun h.2 i)
  have hX : Aᵀ *ᵥ (fun j => (v j).re)
      = μ.re • (fun j => (v j).re) - μ.im • (fun j => (v j).im) := by
    funext i
    have h := congrArg Complex.re (hev i)
    rw [mapMatrix_mulVec_re] at h
    simp only [Complex.mul_re] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hY : Aᵀ *ᵥ (fun j => (v j).im)
      = μ.im • (fun j => (v j).re) + μ.re • (fun j => (v j).im) := by
    funext i
    have h := congrArg Complex.im (hev i)
    rw [mapMatrix_mulVec_im] at h
    simp only [Complex.mul_im] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hlt := stable_of_lyapunov hE hP hstat μ.re μ.im _ _ hxy hX hY
  have hsq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  by_contra hge
  push_neg at hge
  nlinarith [norm_nonneg μ]

/-- Equivalencia: forma de Lyapunov si y solo si todo autovalor complejo de `A` tiene módulo < 1. -/
theorem lyapunov_iff_spectrum (hn : 0 < n) {A E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosDef) :
    (∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ P = A * P * Aᵀ + E) ↔
      ∀ μ ∈ spectrum ℂ ((algebraMap ℝ ℂ).mapMatrix A), ‖μ‖ < 1 := by
  constructor
  · rintro ⟨P, hP, hstat⟩ μ hμ
    refine spectrum_lt_one_of_lyapunov hE hP hstat μ ?_
    have h : (algebraMap ℝ ℂ).mapMatrix Aᵀ = ((algebraMap ℝ ℂ).mapMatrix A)ᵀ := by
      ext i j; rfl
    rw [h, spectrum_transpose]
    exact hμ
  · exact exists_lyapunov_of_spectrum hn hE

#print axioms spectrum_lt_one_of_lyapunov
#print axioms lyapunov_iff_spectrum

end QAudit
