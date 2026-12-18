import Mathlib
import QuantumPercolationAudit.Vocabulary.CellResidual

/- Copied verbatim from `QuantumPercolation/CellMatrix.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open ContinuousLinearMap LatticeProb
open scoped InnerProductSpace Matrix
noncomputable section
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d))

def boxMatrix : Matrix Q Q ℝ := Matrix.of fun x y => (boxOperator ω Q (delta y) x).re

theorem boxMatrix_symmetric : (boxMatrix ω Q).IsHermitian := by
  have h : adjoint (boxOperator ω Q) = boxOperator ω Q := boxOperator_selfAdjoint ω Q
  ext x y
  change (boxOperator ω Q (delta x) y).re = (boxOperator ω Q (delta y) x).re
  rw [← inner_delta, ← inner_delta x, ← h, adjoint_inner_right, h]
  exact inner_re_symm (𝕜 := ℂ) _ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def asWave : EuclideanSpace ℝ ι →ₗ[ℝ] Waves ι where
  toFun u := ∑ i, (u i : ℂ) • delta i
  map_add' := by
    intro u v
    simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro r u
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((r * u i : ℝ) : ℂ) • delta i = r • ((u i : ℂ) • delta i)
    rw [Complex.ofReal_mul, mul_smul]
    apply lp.ext
    funext j
    change (r : ℂ) • (((u i : ℂ) • delta i) j) = r • (((u i : ℂ) • delta i) j)
    exact Complex.coe_smul _ _

end
end QuantumPercolation
