import Mathlib
import QuantumPercolationAudit.Vocabulary.Component
import QuantumPercolationAudit.Vocabulary.Probability.BernoulliBond

/- Copied verbatim from `QuantumPercolation/Critical.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open MeasureTheory LatticeProb
variable {d : ℕ} {p : unitInterval}

noncomputable def criticalProbability (d : ℕ) : unitInterval :=
  sSup {p | bondLaw d p {ω | (cluster ω 0).Infinite} = 0}

def UniqueInfinite (ω : Config d) : Prop :=
  ∃ a : Site d, (cluster ω a).Infinite ∧
    ∀ b : Site d, (cluster ω b).Infinite → cluster ω b = cluster ω a

/-- X1 in the zero-or-one form of Grimmett's uniqueness theorem. -/
def UniquenessInput (d : ℕ) (p : unitInterval) : Prop :=
  (∀ᵐ ω ∂bondLaw d p, ∀ a : Site d, (cluster ω a).Finite) ∨
    (∀ᵐ ω ∂bondLaw d p, UniqueInfinite ω)

end QuantumPercolation
