import Mathlib
import QuantumPercolationAudit.Vocabulary.ChemicalInput

/- Copied verbatim from `QuantumPercolation/ChemicalShell.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open MeasureTheory Filter LatticeProb Set Finite
noncomputable section
variable {d : ℕ} {p : unitInterval} {a c : ℝ} {K : ℕ}

def detourShell (A : ℝ) (x : Site d) (n : ℕ) : Set (Config d) :=
  ⋃ y ∈ (largeCubeFinset x n).filter (fun y => latticeDist x y = n), detour x y (A*n)

end
end QuantumPercolation
