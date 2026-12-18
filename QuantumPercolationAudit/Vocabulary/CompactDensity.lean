import Mathlib
import QuantumPercolationAudit.Vocabulary.BoxRate

/- Copied verbatim from `QuantumPercolation/CompactDensity.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Set Filter Function
open scoped Topology
noncomputable section

variable {ι : Type} (T : Waves ι →L[ℂ] Waves ι) (z : ℝ)

def compactModes : Submodule ℂ (Waves ι) :=
  Submodule.span ℂ {u | (support ⇑u).Finite ∧ T u = (z : ℂ) • u}

variable {d : ℕ} {m a b : ℝ} (ω : Config d)

end
end QuantumPercolation
