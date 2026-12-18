import QuantumPercolation.Finite.Counts
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Matrix part of the marked-site comparison in Section 5.3. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix Matrix.Norms.Operator

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

private noncomputable def quadraticEvaluation (x : e → ℝ) : Matrix e e ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A => x ⬝ᵥ (A *ᵥ x)
     map_add' := fun A B => by rw [Matrix.add_mulVec, dotProduct_add]
     map_smul' := fun a A => by
       simp only [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] } :
    Matrix e e ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Differentiate the inverse of an affine path at any invertible point.
The formula applies to indefinite matrices via their normed algebra. -/
theorem hasDerivAt_ringInverse_affine {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    [NormedAlgebra ℝ R] (A V : R) (s : ℝ) (h : IsUnit (A - s • V)) :
    HasDerivAt (fun r : ℝ => Ring.inverse (A - r • V))
      (Ring.inverse (A - s • V) * V * Ring.inverse (A - s • V)) s := by
  let H := fun r : ℝ => A - r • V
  obtain ⟨u, hu⟩ := h
  have hH : HasDerivAt H (-V) s := by
    convert (((hasDerivAt_id s).smul_const V).const_sub A) using 1
    all_goals first | rfl | simp
  have hi : (↑(u⁻¹) : R) = Ring.inverse (H s) := by
    change (↑(u⁻¹) : R) = Ring.inverse (A - s • V)
    rw [← hu, Ring.inverse_unit]
  have hd := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hd' : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (H s)) (Ring.inverse (H s))) (H s) := by
    rwa [hi, hu] at hd
  have hcomp := hd'.comp_hasDerivAt s hH
  simpa only [Function.comp_def, H, _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    mul_neg, neg_mul, neg_neg] using hcomp

omit [DecidableEq e] in
private theorem quadratic_congruence (D : Matrix e e ℝ) (B : Matrix e o ℝ) (g : o → ℝ) :
    (B.transpose * D * B).toQuadraticForm' g = (B *ᵥ g) ⬝ᵥ (D *ᵥ (B *ᵥ g)) := by
  rw [matrixQuadratic_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec g B.transpose, Matrix.vecMul_transpose]

/-- The derivative of a Schur quadratic form is the perturbation
quadratic form on the inverse image of its coupling vector. -/
theorem hasDerivAt_schur_quadratic (A V : Matrix e e ℝ) (B : Matrix e o ℝ)
    (s : ℝ) (h : IsUnit (A - s • V)) (hH : (A - s • V).IsHermitian) (g : o → ℝ) :
    HasDerivAt (fun r : ℝ => (B.transpose * (A - r • V)⁻¹ * B).toQuadraticForm' g)
      (V.toQuadraticForm' ((A - s • V)⁻¹ *ᵥ (B *ᵥ g))) s := by
  let x := B *ᵥ g
  have hh := (quadraticEvaluation x).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_ringInverse_affine A V s h)
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at hh
  have hinv : ((A - s • V)⁻¹).transpose = (A - s • V)⁻¹ := by
    have := hH.inv.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hfun : (fun r : ℝ => (B.transpose * (A - r • V)⁻¹ * B).toQuadraticForm' g) =
      (fun r : ℝ => x ⬝ᵥ ((A - r • V)⁻¹ *ᵥ x)) := by
    funext r
    exact quadratic_congruence _ B g
  have hform := quadratic_congruence V (A - s • V)⁻¹ x
  rw [hinv] at hform
  have hval : V.toQuadraticForm' ((A - s • V)⁻¹ *ᵥ x) =
      x ⬝ᵥ (((A - s • V)⁻¹ * V * (A - s • V)⁻¹) *ᵥ x) :=
    (matrixQuadratic_apply _ _).trans (hform.symm.trans (matrixQuadratic_apply _ _))
  rw [hfun]
  change HasDerivAt _ (V.toQuadraticForm' ((A - s • V)⁻¹ *ᵥ x)) s
  rw [hval]
  exact hh

/-- A signed activation path increases the Schur count if its derivative
quadratic form is nonnegative on every inverse field. -/
theorem strictCountAbove_schur_mono_of_field (A V : Matrix e e ℝ) (B : Matrix e o ℝ)
    (hunit : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsUnit (A - s • V))
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (A - s • V).IsHermitian)
    (hsign : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ g : o → ℝ,
      0 ≤ V.toQuadraticForm' ((A - s • V)⁻¹ *ᵥ (B *ᵥ g))) :
    strictCountAbove (B.transpose * A⁻¹ * B) 1 ≤
      strictCountAbove (B.transpose * (A - V)⁻¹ * B) 1 := by
  apply strictCountAbove_mono_of_quadratic_le
  intro g
  let f := fun s : ℝ => (B.transpose * (A - s • V)⁻¹ * B).toQuadraticForm' g
  have hd s (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
    hasDerivAt_schur_quadratic A V B s (hunit s hs) (hH s hs) g
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s (interior_subset hs)).deriv]
      exact hsign s (interior_subset hs) g
  simpa [f] using hmono (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) zero_le_one

end QuantumPercolation.Finite
