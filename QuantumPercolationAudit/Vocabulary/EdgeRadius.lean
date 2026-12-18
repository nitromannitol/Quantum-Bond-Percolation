import Mathlib
import QuantumPercolationAudit.Vocabulary.EdgeNeighbors

/- Copied verbatim from `QuantumPercolation/EdgeRadius.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb
noncomputable section
variable {d : ℕ}

def latticeRadius (R : CellIndex d → ℕ) (x : Site d) := 3 + 2 * (oddNeighbors x).sup R

end
end QuantumPercolation
