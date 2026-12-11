import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Matrix Real

namespace QAudit

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Información predictiva gaussiana I_pred(P, E) = (1/2) log(det P) - (1/2) log(det E). -/
noncomputable def Ipred (P E : Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log P.det - (1 / 2 : ℝ) * Real.log E.det

/-- Información de corte I_cut definida como el defecto complementario I_pred - J. -/
noncomputable def Icut (Jval : ℝ) (P E : Matrix n n ℝ) : ℝ :=
  Ipred P E - Jval

/-- Proposición 35 (descomposición extensiva): I_pred = I_cut + J. -/
theorem Ipred_eq_Icut_add_J (Jval : ℝ) (P E : Matrix n n ℝ) :
    Ipred P E = Icut Jval P E + Jval := by
  unfold Icut
  ring

/-- Forma equivalente como razón de determinantes cuando det P > 0 y det E > 0. -/
theorem Ipred_eq_half_log_div {P E : Matrix n n ℝ}
    (hP : 0 < P.det) (hE : 0 < E.det) :
    Ipred P E = (1 / 2 : ℝ) * Real.log (P.det / E.det) := by
  unfold Ipred
  rw [Real.log_div (ne_of_gt hP) (ne_of_gt hE)]
  ring

/-- Suma directa de bloques (producto tensorial en Open_G) para matrices cuadradas. -/
def blockDiagSum (X : Matrix n n ℝ) (Y : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks X 0 0 Y

/-- El determinante del producto tensorial es el producto de los determinantes. -/
theorem det_blockDiagSum (X : Matrix n n ℝ) (Y : Matrix m m ℝ) :
    (blockDiagSum X Y).det = X.det * Y.det := by
  unfold blockDiagSum
  exact Matrix.det_fromBlocks_zero₁₂ X 0 Y

/-- Proposición 31 (aditividad de I_pred bajo ⊗ en Open_G). -/
theorem Ipred_add_tensor
    {P₁ E₁ : Matrix n n ℝ} {P₂ E₂ : Matrix m m ℝ}
    (hP₁ : 0 < P₁.det) (hE₁ : 0 < E₁.det)
    (hP₂ : 0 < P₂.det) (hE₂ : 0 < E₂.det) :
    Ipred (blockDiagSum P₁ P₂) (blockDiagSum E₁ E₂) =
      Ipred P₁ E₁ + Ipred P₂ E₂ := by
  unfold Ipred
  rw [det_blockDiagSum P₁ P₂, det_blockDiagSum E₁ E₂]
  rw [Real.log_mul (ne_of_gt hP₁) (ne_of_gt hP₂)]
  rw [Real.log_mul (ne_of_gt hE₁) (ne_of_gt hE₂)]
  ring

/-- Corolario directo para matrices definidas positivas (PosDef) en Open_G. -/
theorem Ipred_add_tensor_posDef
    {P₁ E₁ : Matrix n n ℝ} {P₂ E₂ : Matrix m m ℝ}
    (hP₁ : P₁.PosDef) (hE₁ : E₁.PosDef)
    (hP₂ : P₂.PosDef) (hE₂ : E₂.PosDef) :
    Ipred (blockDiagSum P₁ P₂) (blockDiagSum E₁ E₂) =
      Ipred P₁ E₁ + Ipred P₂ E₂ :=
  Ipred_add_tensor hP₁.det_pos hE₁.det_pos hP₂.det_pos hE₂.det_pos

end QAudit

#print axioms QAudit.Ipred_eq_Icut_add_J
#print axioms QAudit.Ipred_eq_half_log_div
#print axioms QAudit.det_blockDiagSum
#print axioms QAudit.Ipred_add_tensor
#print axioms QAudit.Ipred_add_tensor_posDef
