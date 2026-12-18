import Mathlib
import QuantumPercolationAudit.Vocabulary.LatticeProb.Site

/- Copied verbatim from `QuantumPercolation/Model.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation

open LatticeProb
variable {d : ℕ}

/-- The lower endpoint and the coordinate direction specify the bond. -/
abbrev Bond (d : ℕ) := Site d × Fin d

/-- All lattice vertices remain present, even when every incident bond is closed. -/
abbrev Config (d : ℕ) := Bond d → Bool

/-- The sum over the open bonds incident to x. -/
noncomputable def adjacency (ω : Config d) (u : Site d → ℂ) (x : Site d) : ℂ :=
  ∑ i : Fin d, ((if ω (x, i) then u (x + unit i) else 0) +
    (if ω (x - unit i, i) then u (x - unit i) else 0))

end QuantumPercolation
