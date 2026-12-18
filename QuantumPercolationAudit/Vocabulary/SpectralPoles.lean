import Mathlib
import QuantumPercolationAudit.Vocabulary.SpectralTestPoints

/- Copied verbatim from `QuantumPercolation/SpectralPoles.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Polynomial Set
noncomputable section
variable {β : Type} [Fintype β] (s : Finset ℝ) (v : ℝ → β → ℝ)

def denominator := ∏ t ∈ s, (X - C t)

def numerator (i : β) := ∑ t ∈ s, C (v t i) * denominator (s.erase t)

def boundaryPolynomial (τ : ℝ) :=
  (∑ i, (numerator s v i) ^ 2) - C (τ ^ 2) * (denominator s) ^ 2

omit [Fintype β] in

omit [Fintype β] in

end
end QuantumPercolation
