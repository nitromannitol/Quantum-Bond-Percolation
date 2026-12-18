import QuantumPercolation.Finite.Inertia
import QuantumPercolation.Finite.Incidence

/-! Strict finite eigenvalue counts, their order under activation changes,
and the Schur count equation. -/

namespace QuantumPercolation.Finite

open Matrix QuadraticMap QuadraticForm
open scoped Matrix

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

theorem negativeIndex_congr (A P Q : Matrix e e ℝ) (hp : P * Q = 1) (hq : Q * P = 1) :
    negativeIndex (P.transpose * A * P) = negativeIndex A := by
  have h : Equivalent (P.transpose * A * P).toQuadraticForm' A.toQuadraticForm' := by
    refine ⟨{ toLinearEquiv := Matrix.toLin'OfInv hq hp
              map_app' := fun x => ?_ }⟩
    change A.toQuadraticForm' (P *ᵥ x) = (P.transpose * A * P).toQuadraticForm' x
    simp only [matrixQuadratic_apply, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec x P.transpose, Matrix.vecMul_transpose]
  exact h.sigNeg_eq

theorem negativeIndex_diagonal (d : e → ℝ) :
    negativeIndex (diagonal d) = {i | d i < 0}.ncard := by
  have h : (diagonal d).toQuadraticForm' = weightedSumSquares ℝ d := by
    ext x
    simp only [matrixQuadratic_apply, dotProduct, Matrix.mulVec_diagonal,
      weightedSumSquares_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [negativeIndex, h, sigNeg_weightedSumSquares]

/-- Count eigenvalues strictly above a threshold, including multiplicity
for symmetric real matrices. -/
noncomputable def strictCountAbove (A : Matrix e e ℝ) (t : ℝ) : ℕ :=
  negativeIndex (t • (1 : Matrix e e ℝ) - A)

theorem strictCountAbove_eq (A : Matrix e e ℝ) (hA : A.IsHermitian) (t : ℝ) :
    strictCountAbove A t = {i | t < hA.eigenvalues i}.ncard := by
  let U : Matrix e e ℝ := hA.eigenvectorUnitary
  have hU : U.transpose * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U * U.transpose = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : U.transpose * A * U = diagonal hA.eigenvalues := by
    have hcoeff : (RCLike.ofReal ∘ hA.eigenvalues : e → ℝ) = hA.eigenvalues := by
      funext i
      rfl
    simpa only [Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, hcoeff,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hshift : U.transpose * (t • (1 : Matrix e e ℝ) - A) * U =
      diagonal (fun i => t - hA.eigenvalues i) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hU, hdiag, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_sub]
  rw [strictCountAbove, ← negativeIndex_congr _ U U.transpose hU' hU, hshift,
    negativeIndex_diagonal]
  simp only [sub_neg]

/-- Quadratic form order reverses strict negative indices. -/
theorem negativeIndex_anti_of_quadratic_le {A B : Matrix e e ℝ}
    (h : ∀ x, A.toQuadraticForm' x ≤ B.toQuadraticForm' x) :
    negativeIndex B ≤ negativeIndex A := by
  obtain ⟨V, hV, hp⟩ := exists_finrank_eq_sigNeg_and_negDef B.toQuadraticForm'
  rw [negativeIndex, ← hV]
  apply le_sigNeg_of_negDef
  intro v hv
  have hb := hp v hv
  simpa [QuadraticMap.restrict_apply] using
    lt_of_lt_of_le (show 0 < -(B.toQuadraticForm' v) from hb) (neg_le_neg (h v))

/-- The strict count is monotone in the quadratic form, at every threshold. -/
theorem strictCountAbove_mono_of_quadratic_le {A B : Matrix e e ℝ}
    (h : ∀ x, A.toQuadraticForm' x ≤ B.toQuadraticForm' x) (t : ℝ) :
    strictCountAbove A t ≤ strictCountAbove B t := by
  apply negativeIndex_anti_of_quadratic_le
  intro x
  have hx := h x
  simp only [matrixQuadratic_apply, Matrix.sub_mulVec, dotProduct_sub] at hx ⊢
  linarith

theorem evenSquare_quadratic_apply (B : Matrix e o ℝ) (a : o → ℝ) (x : e → ℝ) :
    (evenSquare B a).toQuadraticForm' x =
      ∑ i, a i * ((B.transpose *ᵥ x) i) ^ 2 := by
  rw [matrixQuadratic_apply, evenSquare, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]
  rw [show x ᵥ* B = B.transpose *ᵥ x by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The even-side eigenvalue count is increasing in every activation. -/
theorem strictCountAbove_evenSquare_mono (B : Matrix e o ℝ) {a a' : o → ℝ} (h : a ≤ a') (t : ℝ) :
    strictCountAbove (evenSquare B a) t ≤ strictCountAbove (evenSquare B a') t := by
  apply strictCountAbove_mono_of_quadratic_le
  intro x
  simp only [evenSquare_quadratic_apply]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- At positive levels, the count on the even side is at most the number
of incidence columns. -/
theorem strictCountAbove_evenSquare_le (B : Matrix e o ℝ) {a : o → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    strictCountAbove (evenSquare B a) t ≤ Fintype.card o := by
  let C := B * diagonal (Real.sqrt ∘ a)
  have hM : (evenSquare B a).IsHermitian := by
    rw [evenSquare_eq_mul_transpose B ha, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  rw [strictCountAbove_eq _ hM]
  calc
    _ ≤ {i | hM.eigenvalues i ≠ 0}.ncard :=
      Set.ncard_le_ncard (fun i hi => ne_of_gt (ht.trans_lt hi))
    _ = (evenSquare B a).rank := by
      classical
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hM.rank_eq_card_non_zero_eigs]
      rfl
    _ ≤ Fintype.card o := by
      rw [evenSquare_eq_mul_transpose B ha]
      exact (Matrix.rank_mul_le_left C C.transpose).trans C.rank_le_card_width

/-- The restore step in Section 5.1 changes the count above t by the count
above one for the small Schur matrix. -/
theorem strictCountAbove_add_mul_transpose
    (M : Matrix e e ℝ) (B : Matrix e o ℝ) (t : ℝ)
    [Invertible (t • (1 : Matrix e e ℝ) - M)]
    (hM : (t • (1 : Matrix e e ℝ) - M).IsHermitian) :
    strictCountAbove (M + B * B.transpose) t =
      strictCountAbove M t +
        strictCountAbove (B.transpose * (t • (1 : Matrix e e ℝ) - M)⁻¹ * B) 1 := by
  unfold strictCountAbove
  rw [← sub_sub, one_smul]
  exact negativeIndex_sub_mul_transpose _ B hM

end QuantumPercolation.Finite
