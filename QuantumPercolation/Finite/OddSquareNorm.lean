import QuantumPercolation.Finite.AxisGap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! Deterministic norm and power bounds for the initial-scale matrix. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq o]

/-- The quadratic form for an arbitrary pattern and continuous activation
is bounded by the all-open Gram form evaluated on the coordinate moduli. -/
theorem oddSquare_form_le_full_gram (B Bfull : Matrix e o ℝ)
    (hB : ∀ y i, 0 ≤ B y i) (hfull : ∀ y i, B y i ≤ Bfull y i) {a : o → ℝ}
    (ha : ∀ i, a i ≤ 1) (x : o → ℝ) :
    (oddSquare B a).toQuadraticForm' x ≤ (gram Bfull).toQuadraticForm' (fun i => |x i|) := by
  have hf y i : 0 ≤ Bfull y i := (hB y i).trans (hfull y i)
  have hg i j : gram B i j ≤ gram Bfull i j := by
    rw [show gram B i j = ∑ y, B y i * B y j from rfl,
      show gram Bfull i j = ∑ y, Bfull y i * Bfull y j from rfl]
    exact Finset.sum_le_sum fun y _ => mul_le_mul (hfull y i) (hfull y j) (hB y j) (hf y i)
  have hs i : Real.sqrt (a i) ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using ha i⟩)
  have hd i j : oddSquare B a i j ≤ gram Bfull i j := by
    simp only [oddSquare, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Finset.sum_nonneg (fun y _ => mul_nonneg (hB y i) (hB y j))) (hs i))
        (Real.sqrt_nonneg _)).trans ?_
    exact (mul_le_of_le_one_right (Finset.sum_nonneg (fun y _ => mul_nonneg (hB y i) (hB y j)))
      (hs j)).trans (hg i j)
  have hd0 i j : 0 ≤ oddSquare B a i j := by
    simp only [oddSquare, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg (fun y _ => mul_nonneg (hB y i) (hB y j)))) (Real.sqrt_nonneg _)
  simp only [matrixQuadratic_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    x i * (oddSquare B a i j * x j) = oddSquare B a i j * (x i * x j) := by ring
    _ ≤ oddSquare B a i j * (|x i| * |x j|) := by
      rw [← abs_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (hd0 i j)
    _ ≤ gram Bfull i j * (|x i| * |x j|) :=
      mul_le_mul_of_nonneg_right (hd i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

/-- The spectral bound on the eigenvalues of a symmetric matrix controls
the Euclidean operator norm. -/
theorem norm_toEuclideanLin_le_of_abs_eigenvalues_le (A : Matrix o o ℝ) (hA : A.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (he : ∀ i, |hA.eigenvalues i| ≤ C) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let eqv : Fin (Fintype.card o) ≃ o := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he' (i : Fin (Fintype.card o)) : |hT.eigenvalues finrank_euclideanSpace i| ≤ C := by
    simpa only [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀,
      show (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (eqv i) = i from eqv.symm_apply_apply i]
      using he (eqv i)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  change ‖A.toEuclideanLin x‖ ≤ C * ‖x‖
  have hcoord (i : Fin (Fintype.card o)) :
      b.repr (A.toEuclideanLin x) i = hT.eigenvalues finrank_euclideanSpace i * b.repr x i :=
    hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace x i
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hC (norm_nonneg _))
  rw [← b.repr.norm_map (A.toEuclideanLin x), ← b.repr.norm_map x, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hcoord, mul_pow, ← sq_abs (hT.eigenvalues finrank_euclideanSpace i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (he' i) 2) (sq_nonneg _)

/-- A quadratic gap for the full pattern is inherited by all patterns
and all completions. -/
theorem norm_oddSquare_le_of_full_gram_form (B Bfull : Matrix e o ℝ)
    (hB : ∀ y i, 0 ≤ B y i) (hfull : ∀ y i, B y i ≤ Bfull y i)
    {a : o → ℝ} (ha : ∀ i, a i ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hform : ∀ x, (gram Bfull).toQuadraticForm' x ≤ C * ∑ i, (x i)^2) :
    ‖(oddSquare B a).toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
  let D := oddSquare B a
  have hp : D.PosSemidef := by
    rw [show D = oddSquare B a from rfl, oddSquare_eq_transpose_mul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  apply norm_toEuclideanLin_le_of_abs_eigenvalues_le D hp.isHermitian hC
  intro i
  let w := hp.isHermitian.eigenvectorBasis i
  change |hp.isHermitian.eigenvalues i| ≤ C
  rw [abs_of_nonneg (hp.eigenvalues_nonneg i)]
  have hw : ‖w‖ = 1 := hp.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hsq : ∑ j, (w j)^2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
  have hq := (oddSquare_form_le_full_gram B Bfull hB hfull ha (⇑w)).trans (hform (fun j => |w j|))
  change D.toQuadraticForm' (⇑w) ≤ C * ∑ j, |w j|^2 at hq
  have he : D *ᵥ (⇑w) = hp.isHermitian.eigenvalues i • (⇑w) := hp.isHermitian.mulVec_eigenvectorBasis i
  rw [matrixQuadratic_apply, he, dotProduct_smul, smul_eq_mul] at hq
  simpa only [dotProduct, ← pow_two, sq_abs, hsq, mul_one] using hq

end QuantumPercolation.Finite
