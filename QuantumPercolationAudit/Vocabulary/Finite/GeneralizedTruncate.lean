import Mathlib
import QuantumPercolationAudit.Vocabulary.BoxRate
import QuantumPercolationAudit.Vocabulary.Probability.BernoulliBond

/- Copied verbatim from `QuantumPercolation/Finite/GeneralizedTruncate.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation.Finite
open LatticeProb ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ}

/-- Extend an arbitrary cell function by zero on the even sites. -/
def oddPointExtension (u : CellIndex d → ℂ) (x : Site d) : ℂ :=
  if h : IsOddSite x then u ((cellEquiv d).symm ⟨x,h⟩) else 0

/-- The pointwise squared adjacency restricted to the odd sites. -/
def cellPointAction (ω : Config d) (u : CellIndex d → ℂ) (x : CellIndex d) : ℂ :=
  adjacency ω (adjacency ω (oddPointExtension u)) (siteOfCell x).val

end
end QuantumPercolation.Finite
