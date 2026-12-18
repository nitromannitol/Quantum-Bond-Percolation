import Mathlib
import QuantumPercolationAudit.Vocabulary.BoxRate
import QuantumPercolationAudit.Vocabulary.Probability.BernoulliBond

/- Copied verbatim from `QuantumPercolation/BadShell.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open MeasureTheory Set
noncomputable section
variable {d : ℕ} (x : CellIndex d) (a b m : ℝ)

def shell (s : ℕ) := (cellBall x s).filter (fun y => cellDist x y = s)

def badPair (s : ℕ) (y : CellIndex d) : Set (Config d) :=
  {ω | (badBox ω x a b m s ∩ badBox ω y a b m s).Nonempty}

def badShell (s : ℕ) : Set (Config d) := ⋃ y ∈ shell x s, badPair x a b m s y

end
end QuantumPercolation
