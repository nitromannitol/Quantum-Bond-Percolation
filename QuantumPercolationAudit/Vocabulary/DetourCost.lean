import Mathlib
import QuantumPercolationAudit.Vocabulary.ChemicalShell
import QuantumPercolationAudit.Vocabulary.LastEvent

/- Copied verbatim from `QuantumPercolation/DetourCost.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb Filter MeasureTheory
noncomputable section
variable {d K : ℕ} {p : unitInterval} {a c : ℝ}

def detourMax (A : ℝ) (ω : Config d) (x : Site d) :=
  lastEvent (detourShell A x) 0 ω

def detourAllowance (A : ℝ) (ω : Config d) (x : Site d) :=
  let M := detourMax A ω x
  A * ((M:ℝ)+1) + ((2*M+1)^d : ℕ)

def PathComparison (A : ℝ) (ω : Config d) : Prop :=
  ∀ x : Site d, ∀ y ∈ cluster ω x, (chemicalDist ω x y:ℝ) ≤
    A * latticeDist x y + detourAllowance A ω x

end
end QuantumPercolation
