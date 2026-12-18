import Mathlib
import QuantumPercolationAudit.Vocabulary.EdgeRadius
import QuantumPercolationAudit.Vocabulary.Finite.GeneralizedDecay
import QuantumPercolationAudit.Vocabulary.InitialProbability
import QuantumPercolationAudit.Vocabulary.ShellSeries

/- Copied verbatim from `QuantumPercolation/EdgeEvent.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Filter MeasureTheory LatticeProb Set Module.End Finite
noncomputable section
variable {d L : ℕ} {p : unitInterval}

def edgeRate (d : ℕ) (p : unitInterval) := initialRate d p / 2

def edgeCellRadius (p : unitInterval) (L : ℕ) (x : CellIndex d) :=
  cellRadius x (gammaTop d - ((L:ℝ)^5)⁻¹) (gammaTop d) (edgeRate d p) L

def edgeRadius (p : unitInterval) (L : ℕ) (ω : Config d) (x : Site d) : ℝ :=
  latticeRadius (fun i => edgeCellRadius p L i ω) x

structure EdgeEvent (p : unitInterval) (L : ℕ) (ω : Config d) : Prop where
  envelope : ∀ (X : Calculus) (x y : Site d),
    (latticeResolution X ω).envelope (Icc 0 (edgeWidth d L)) x y ≤
      Real.exp (-(edgeRate d p/128) * max ((latticeDist x y:ℝ) - edgeRadius p L ω x) 0)
  compact : ∀ z ∈ squaredWindow d L, IsAlgebraic ℚ z → ∀ _S : Resolution (cellOperator ω),
    (compactModes (cellOperator ω) z).topologicalClosure =
      eigenspace (cellOperator ω).toLinearMap (z:ℂ)
  finite : ∀ _S : Resolution (cellOperator ω), ∀ z ∈ squaredWindow d L,
    Transcendental ℚ z → FiniteDimensional ℂ (eigenspace (cellOperator ω).toLinearMap (z:ℂ))
  generalized : ∀ z ∈ squaredWindow d L, Transcendental ℚ z → ∀ u : CellIndex d → ℂ,
    (∀ i, cellPointAction ω u i = (z:ℂ)*u i) → CellPolynomialBounded u →
    ∀ i, u i ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∀ j, ‖u j‖ ≤ C * Real.exp (-(edgeRate d p/64) * cellDist i j)

end
end QuantumPercolation
