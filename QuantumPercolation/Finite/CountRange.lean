import QuantumPercolation.Finite.MarkedComparison
import QuantumPercolation.Finite.Background

/-! Consequences of the strict Schur count formula used in the shell
iteration. -/

namespace QuantumPercolation.Finite

open Matrix QuadraticForm

variable {e o g : Type*} [Fintype e] [Fintype o] [Fintype g]
  [DecidableEq e] [DecidableEq o] [DecidableEq g]

theorem strictCountAbove_le_card (A : Matrix e e ℝ) (t : ℝ) :
    strictCountAbove A t ≤ Fintype.card e := by
  unfold strictCountAbove negativeIndex sigNeg
  exact (sigPos_le_finrank _).trans (by simp)

omit [Fintype e] [DecidableEq e] in
theorem evenSquare_add (B : Matrix e o ℝ) (a a' : o → ℝ) :
    evenSquare B (a + a') = evenSquare B a + evenSquare B a' := by
  ext x y
  simp [evenSquare_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Once the background count is fixed, the spread between restored
counts is at most the number of restored columns. -/
theorem strictCountAbove_restore_sub_le (M₀ M₁ : Matrix e e ℝ) (R : Matrix e g ℝ) (t : ℝ)
    [Invertible (t • (1 : Matrix e e ℝ) - M₀)]
    [Invertible (t • (1 : Matrix e e ℝ) - M₁)]
    (h₀ : (t • (1 : Matrix e e ℝ) - M₀).IsHermitian)
    (h₁ : (t • (1 : Matrix e e ℝ) - M₁).IsHermitian)
    (heq : strictCountAbove M₁ t = strictCountAbove M₀ t) :
    strictCountAbove (M₁ + R * R.transpose) t - strictCountAbove (M₀ + R * R.transpose) t ≤
      Fintype.card g := by
  rw [strictCountAbove_add_mul_transpose M₁ R t h₁,
    strictCountAbove_add_mul_transpose M₀ R t h₀, heq]
  have h := strictCountAbove_le_card (R.transpose * (t • (1 : Matrix e e ℝ) - M₁)⁻¹ * R) 1
  omega

end QuantumPercolation.Finite
