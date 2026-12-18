import QuantumPercolation.Finite.ParentInverse
import QuantumPercolation.Finite.CompletionGap

/-! Passing the intermediate two-count window to the actual enlarged
frozen set. -/

namespace QuantumPercolation.Finite

open Matrix Module.End
open scoped InnerProductSpace

variable {d : ℕ}

/-- Once the intermediate test window is common, the actual enlarged
frozen common space has the same confinement and the parent gap and
projected inverse follow uniformly over its completions. -/
theorem parent_star_gap_of_nested_window
    (Q : Finset (OddSite d)) (b : StarPatterns d) {O A O' A' : Set Q}
    (hOO : O ⊆ O') (hAA : A' ⊆ A) (hnew : O' \ O ⊆ A)
    {a : Q → ℝ} (haO : ∀ i ∈ O', a i = 1) (haA : ∀ i ∉ O', i ∉ A' → a i = 0)
    {lo hi z : ℝ} (L : ℕ)
    (hlo : 2 * Real.exp (-Real.sqrt L) < z - lo)
    (hhi : 2 * Real.exp (-Real.sqrt L) < hi - z)
    (hs : spectralSubspace (oddSquare (starIncidence Q b) a).toEuclideanLin (Set.Ioc lo hi) ≤
      commonSpace (gram (starIncidence Q b)) O A) :
    let B := starIncidence Q b
    let U := commonSpace (gram B) O' A'
    let T := (oddSquare B a).toEuclideanLin.restrict
      (oddSquare_preserves_orthogonal_commonSpace B haO haA)
    (∀ t : ℝ, HasEigenvalue T t → 2 * Real.exp (-Real.sqrt L) < |t - z|) ∧
    ∀ t ∈ testWindow L z, ∃ R : Matrix Q Q ℝ,
      IsProjectedInverse U (t • (1 : Matrix Q Q ℝ) - oddSquare B a) R ∧
      ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.exp (Real.sqrt L) ∧
      ∀ i j, |R i j| ≤ Real.exp (Real.sqrt L) := by
  let B := starIncidence Q b
  exact parent_gap_and_inverse_of_window (oddSquare B a) (oddSquare_isSymmetric B a)
    (commonSpace (gram B) O' A') (oddSquare_preserves_commonSpace B haO haA)
    (oddSquare_preserves_orthogonal_commonSpace B haO haA) L hlo hhi
    (hs.trans (commonSpace_le_commonSpace_of_freeze hOO hAA hnew))

end QuantumPercolation.Finite
