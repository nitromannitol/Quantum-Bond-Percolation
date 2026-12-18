import Mathlib
import QuantumPercolationAudit.Vocabulary.Finite.GeneralizedTruncate

/- Copied verbatim from `QuantumPercolation/Finite/GeneralizedDecay.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation.Finite
open Filter Set
noncomputable section
variable {d : ℕ}

/-- Polynomial growth measured from any one cell. -/
def CellPolynomialBounded (u : CellIndex d → ℂ) : Prop :=
  ∃ a : CellIndex d, ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧
    ∀ y, ‖u y‖ ≤ C * (1 + (cellDist a y : ℝ))^n

end
end QuantumPercolation.Finite
