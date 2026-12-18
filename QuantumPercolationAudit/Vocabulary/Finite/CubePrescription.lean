import Mathlib
import QuantumPercolationAudit.Vocabulary.Component

/- Copied verbatim from `QuantumPercolation/Finite/CubePrescription.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n r : ℕ}

/-- The full centered coordinate cube of integral radius r. -/
noncomputable def largeCubeFinset (c : Site d) (r : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ))

end QuantumPercolation.Finite
