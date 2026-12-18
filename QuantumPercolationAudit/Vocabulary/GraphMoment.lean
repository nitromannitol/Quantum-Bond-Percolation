import Mathlib
import QuantumPercolationAudit.Vocabulary.DetourCost
import QuantumPercolationAudit.Vocabulary.EdgeRadius
import QuantumPercolationAudit.Vocabulary.ShellSeries

/- Copied verbatim from `QuantumPercolation/GraphMoment.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open MeasureTheory LatticeProb
variable {d : ℕ} {p : unitInterval} {A c C : ℝ}

noncomputable def graphRadius (A : ℝ) (R : Config d → Site d → ℝ) (ω : Config d) (x : Site d) :=
  A * R ω x + detourAllowance A ω x

end QuantumPercolation
