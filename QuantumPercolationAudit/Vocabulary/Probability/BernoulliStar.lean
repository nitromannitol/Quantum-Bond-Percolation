import Mathlib
import QuantumPercolationAudit.Vocabulary.Probability.BernoulliBond

/- Copied verbatim from `QuantumPercolation/Probability/BernoulliStar.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace QuantumPercolation

/-- The all-closed star. -/
def closedStar (d : ℕ) : Star d := fun _ => false

/-- The opening rate, equal to the probability that a star is nonempty. -/
noncomputable def starActivation (d : ℕ) (p : unitInterval) : unitInterval :=
  ⟨(starLaw d p).real ({closedStar d}ᶜ), measureReal_nonneg, measureReal_le_one⟩

end QuantumPercolation
