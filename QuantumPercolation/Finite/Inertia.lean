import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! Strict inertia and the two Schur eliminations in Section 5. -/

namespace QuantumPercolation.Finite

open Matrix QuadraticMap QuadraticForm
open scoped Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The strictly negative index of a real matrix's quadratic form. -/
noncomputable def negativeIndex (A : Matrix m m ℝ) : ℕ :=
  sigNeg A.toQuadraticForm'

theorem matrixQuadratic_apply (A : Matrix m m ℝ) (x : m → ℝ) :
    A.toQuadraticForm' x = x ⬝ᵥ (A *ᵥ x) := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

private theorem sigNeg_prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (q : QuadraticForm ℝ E) (r : QuadraticForm ℝ F) :
    sigNeg (q.prod r) = sigNeg q + sigNeg r := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨w, ⟨eq⟩⟩ := q.equivalent_weightedSumSquares
  obtain ⟨v, ⟨er⟩⟩ := r.equivalent_weightedSumSquares
  let W := weightedSumSquares ℝ (Sum.elim w v)
  have hW : Equivalent W ((weightedSumSquares ℝ w).prod (weightedSumSquares ℝ v)) := by
    refine ⟨{ toLinearEquiv := LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ
              map_app' := fun x => ?_ }⟩
    simp [W, Fintype.sum_sum_type]
  rw [(show Equivalent _ _ from ⟨eq.prod er⟩).sigNeg_eq, ← hW.sigNeg_eq,
    (show Equivalent _ _ from ⟨eq⟩).sigNeg_eq, (show Equivalent _ _ from ⟨er⟩).sigNeg_eq]
  simp only [W, sigNeg_weightedSumSquares, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.subtypeSum (p := fun i => Sum.elim w v i < 0))).trans Nat.card_sum

/-- First elimination, pivoting the symmetric top-left block. The
bottom-right block and Schur complement can both be singular. -/
theorem negativeIndex_fromBlocks₁₁ (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    [Invertible A] (hA : A.IsHermitian) :
    negativeIndex (fromBlocks A B B.transpose D) =
      negativeIndex A + negativeIndex (D - B.transpose * A⁻¹ * B) := by
  let q := (fromBlocks A B B.transpose D).toQuadraticForm'
  let r := A.toQuadraticForm'.prod (D - B.transpose * A⁻¹ * B).toQuadraticForm'
  let C := LinearEquiv.sumArrowLequivProdArrow m n ℝ ℝ
  let S := (LinearEquiv.prodComm ℝ (m → ℝ) (n → ℝ)).trans
    (((LinearEquiv.refl ℝ (n → ℝ)).skewProd (LinearEquiv.refl ℝ (m → ℝ))
      (A⁻¹ * B).toLin').trans (LinearEquiv.prodComm ℝ (n → ℝ) (m → ℝ)))
  have he : Equivalent q r := by
    refine ⟨{ toLinearEquiv := C.trans S
              map_app' := fun x => ?_ }⟩
    have h := Matrix.schur_complement_eq₁₁ B D (x ∘ Sum.inl) (x ∘ Sum.inr) hA
    rw [Sum.elim_comp_inl_inr] at h
    simp only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.dotProduct_mulVec] at h
    have h₁ : (C x).1 = x ∘ Sum.inl := rfl
    have h₂ : (C x).2 = x ∘ Sum.inr := rfl
    change r (S (C x)) = q x
    simpa [r, q, S, LinearEquiv.skewProd_apply, Matrix.toLin'_apply,
      matrixQuadratic_apply, h₁, h₂] using h.symm
  exact he.sigNeg_eq.trans (sigNeg_prod _ _)

/-- Second elimination, pivoting the symmetric bottom-right block. -/
theorem negativeIndex_fromBlocks₂₂ (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    [Invertible D] (hD : D.IsHermitian) :
    negativeIndex (fromBlocks A B B.transpose D) =
      negativeIndex (A - B * D⁻¹ * B.transpose) + negativeIndex D := by
  let q := (fromBlocks A B B.transpose D).toQuadraticForm'
  let r := (A - B * D⁻¹ * B.transpose).toQuadraticForm'.prod D.toQuadraticForm'
  let C := LinearEquiv.sumArrowLequivProdArrow m n ℝ ℝ
  let S := (LinearEquiv.refl ℝ (m → ℝ)).skewProd (LinearEquiv.refl ℝ (n → ℝ))
    (D⁻¹ * B.transpose).toLin'
  have he : Equivalent q r := by
    refine ⟨{ toLinearEquiv := C.trans S
              map_app' := fun x => ?_ }⟩
    have h := Matrix.schur_complement_eq₂₂ A B (x ∘ Sum.inl) (x ∘ Sum.inr) hD
    rw [Sum.elim_comp_inl_inr] at h
    simp only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.dotProduct_mulVec] at h
    have h₁ : (C x).1 = x ∘ Sum.inl := rfl
    have h₂ : (C x).2 = x ∘ Sum.inr := rfl
    rw [add_comm ((D⁻¹ * B.transpose) *ᵥ x ∘ Sum.inl) (x ∘ Sum.inr)] at h
    change r (S (C x)) = q x
    simpa [r, q, S, LinearEquiv.skewProd_apply, Matrix.toLin'_apply,
      matrixQuadratic_apply, h₁, h₂, add_comm] using h.symm
  exact he.sigNeg_eq.trans (sigNeg_prod _ _)

theorem negativeIndex_one : negativeIndex (1 : Matrix m m ℝ) = 0 := by
  have h : (1 : Matrix m m ℝ).toQuadraticForm' = weightedSumSquares ℝ (fun _ : m => (1 : ℝ)) := by
    ext x
    simp [matrixQuadratic_apply, dotProduct]
  norm_num [negativeIndex, h, sigNeg_weightedSumSquares]

/-- The strict negative count of the restored matrix is the background
count plus the strict negative count of its small Schur complement. -/
theorem negativeIndex_sub_mul_transpose (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    [Invertible A] (hA : A.IsHermitian) :
    negativeIndex (A - B * B.transpose) =
      negativeIndex A + negativeIndex (1 - B.transpose * A⁻¹ * B) := by
  letI : Invertible (1 : Matrix n n ℝ) := ⟨1, one_mul _, mul_one _⟩
  have h := negativeIndex_fromBlocks₂₂ A B (1 : Matrix n n ℝ) isHermitian_one
  rw [negativeIndex_fromBlocks₁₁ A B 1 hA] at h
  simpa [negativeIndex_one] using h.symm

end QuantumPercolation.Finite
