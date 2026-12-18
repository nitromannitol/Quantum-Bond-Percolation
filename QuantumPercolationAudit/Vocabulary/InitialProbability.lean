import Mathlib
import QuantumPercolationAudit.Vocabulary.CellMatrix
import QuantumPercolationAudit.Vocabulary.Probability.BernoulliStar

/- Copied verbatim from `QuantumPercolation/InitialProbability.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb MeasureTheory Filter Set
noncomputable section

def initialRate (d : ℕ) (p : unitInterval) :=
  min (1/2 : ℝ) (-Real.log ((p : ℝ) / (starActivation d p : ℝ)) / 4)

end
end QuantumPercolation
