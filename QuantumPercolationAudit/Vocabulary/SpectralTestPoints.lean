import Mathlib

/- Copied verbatim from `QuantumPercolation/SpectralTestPoints.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Polynomial Set

def polynomialBad (a b : ℝ) (p : ℝ[X]) := {t ∈ Icc a b | 0 ≤ p.eval t}

end QuantumPercolation
