import Mathlib
import QuantumPercolationAudit.Vocabulary.Calculus
import QuantumPercolationAudit.Vocabulary.CellOperator

/- Copied verbatim from `QuantumPercolation/SpectralParity.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb
noncomputable section
variable {d : ℕ} (X : Calculus) (ω : Config d)

def latticeResolution := X.resolve (H ω) (H_selfAdjoint ω)

end
end QuantumPercolation
