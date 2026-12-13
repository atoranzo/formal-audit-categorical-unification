import QAuditAnalytic.QGLyapunov4

open Matrix

namespace QAudit

variable {n : ℕ}

/-- Una matriz compleja y su traspuesta tienen el mismo espectro. -/
theorem spectrum_transpose (M : Matrix (Fin n) (Fin n) ℂ) :
    spectrum ℂ Mᵀ = spectrum ℂ M := by
  ext μ
  simp only [spectrum.mem_iff]
  have h : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - Mᵀ
      = (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - M)ᵀ := by
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_transpose, transpose_sub]
  rw [h, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]

/-- La dirección contraria también vale con la hipótesis espectral sobre `Aᵀ`. -/
theorem exists_lyapunov_of_spectrum_transpose (hn : 0 < n) {A E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.PosDef)
    (hρ : ∀ μ ∈ spectrum ℂ ((algebraMap ℝ ℂ).mapMatrix Aᵀ), ‖μ‖ < 1) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ P = A * P * Aᵀ + E := by
  refine exists_lyapunov_of_spectrum hn hE (fun μ hμ => hρ μ ?_)
  have h : (algebraMap ℝ ℂ).mapMatrix Aᵀ = ((algebraMap ℝ ℂ).mapMatrix A)ᵀ := by
    ext i j; rfl
  rw [h, spectrum_transpose]
  exact hμ

#print axioms spectrum_transpose
#print axioms exists_lyapunov_of_spectrum_transpose

end QAudit
