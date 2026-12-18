import QuantumPercolation.FieldTransfer
import QuantumPercolation.Finite.Background

/-! Full-parent field equations for the Schur complement. -/

namespace QuantumPercolation
open Matrix
open scoped Matrix
variable {e ι G : Type*} [Fintype e] [Fintype ι] [DecidableEq e] [DecidableEq ι]
  (B : Matrix e ι ℝ) (t : ℝ)

def background (a : ι → ℝ) : Matrix e e ℝ := t • (1 : Matrix e e ℝ) - Finite.evenSquare B a

theorem fieldResidual_transpose (a : ι → ℝ) (v : e → ℝ) :
    fieldResidual (Finite.gram B) t a (B.transpose *ᵥ v) =
      B.transpose *ᵥ (background B t a *ᵥ v) := by
  rw [background, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul, fieldResidual, Finite.evenSquare, Finite.gram,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [show diagonal a *ᵥ (B.transpose *ᵥ v) = a * (B.transpose *ᵥ v) from
    funext (Matrix.mulVec_diagonal _ _)]

noncomputable def schurField (R : Matrix e G ℝ) (a : ι → ℝ) : Matrix ι G ℝ :=
  B.transpose * (background B t a)⁻¹ * R

variable [Fintype G]

theorem schurField_residual (R : Matrix e G ℝ) {a : ι → ℝ}
    (h : IsUnit (background B t a)) (g : G → ℝ) :
    fieldResidual (Finite.gram B) t a (schurField B t R a *ᵥ g) =
      (B.transpose * R) *ᵥ g := by
  rw [schurField, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    fieldResidual_transpose, Matrix.mulVec_mulVec _ (background B t a) _,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.one_mulVec, Matrix.mulVec_mulVec]

theorem schurField_sub_residual (R : Matrix e G ℝ) {a a' : ι → ℝ}
    (ha : IsUnit (background B t a)) (ha' : IsUnit (background B t a')) (g : G → ℝ) :
    fieldResidual (Finite.gram B) t a' (schurField B t R a' *ᵥ g - schurField B t R a *ᵥ g) =
      Finite.gram B *ᵥ ((a' - a) * (schurField B t R a *ᵥ g)) :=
  fieldResidual_sub _ _ ((schurField_residual B t R ha' g).trans (schurField_residual B t R ha g).symm)

end QuantumPercolation
