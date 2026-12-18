import Mathlib
import QuantumPercolationAudit.Vocabulary.SpectralParity
import QuantumPercolationAudit.Vocabulary.SpectralPoles

/- Copied verbatim from `QuantumPercolation/EdgeNeighbors.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb Set ContinuousLinearMap
noncomputable section
variable {d L : ℕ}

def incidentSites (x : Site d) :=
  insert x ((Finset.univ.image fun i : Fin d => x + unit i) ∪
    (Finset.univ.image fun i : Fin d => x - unit i))

def oddNeighbors (x : Site d) :=
  (incidentSites x).preimage (oddEmbedding d) (oddEmbedding d).injective.injOn

end
end QuantumPercolation
