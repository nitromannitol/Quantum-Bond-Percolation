import QuantumPercolation.FieldMax
import QuantumPercolation.ScaleTest

/-! The weighted maximum inequality used for both eigenvectors and resolvent columns. -/

namespace QuantumPercolation
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def weightField (m : ℝ) (φ v : ι → ℝ) : ι → ℝ := fun i => Real.exp (m * φ i) * v i

def LocalContraction (d : ι → ι → ℕ) (G : Finset ι) (h : ℕ)
    (D : Matrix ι ι ℝ) (U : Submodule ℝ (EuclideanSpace ℝ ι)) (t m : ℝ) : Prop :=
  ∀ v : ι → ℝ, WithLp.toLp 2 v ∈ Uᗮ → ∀ x ∉ G,
    (∀ i, d x i ≤ 2*h → ((t • (1 : Matrix ι ι ℝ) - D) *ᵥ v) i = 0) →
    ∀ φ : ι → ℝ, (∀ i j, φ i - φ j ≤ d i j) →
      |weightField m φ v x| ≤ (1/2) * fieldMax Finset.univ (weightField m φ v)

end
end QuantumPercolation
