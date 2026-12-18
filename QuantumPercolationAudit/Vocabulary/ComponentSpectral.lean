import Mathlib
import QuantumPercolationAudit.Vocabulary.EdgeEvent
import QuantumPercolationAudit.Vocabulary.Finite.CubePrescription

/- Copied verbatim from `QuantumPercolation/ComponentSpectral.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb Set Module.End ContinuousLinearMap
noncomputable section
variable {d : ℕ} (ω : Config d) (a : Site d)

def componentResolution (X : Calculus) :=
  X.resolve (compression ω (cluster ω a)) (compression_selfAdjoint ω _)

end
end QuantumPercolation
