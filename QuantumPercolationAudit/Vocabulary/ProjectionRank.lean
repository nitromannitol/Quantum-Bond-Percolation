import Mathlib
import QuantumPercolationAudit.Vocabulary.SpectralResolution

/- Copied verbatim from `QuantumPercolation/ProjectionRank.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Filter Set Module.End
open scoped Topology
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι}

def InfiniteEdgeRank (S : Resolution T) : Prop :=
  ∀ η : ℝ, 0 < η → Cardinal.aleph0 ≤
    Module.rank ℂ (LinearMap.range (S.proj (Icc 0 η) measurableSet_Icc).toLinearMap)

end QuantumPercolation
