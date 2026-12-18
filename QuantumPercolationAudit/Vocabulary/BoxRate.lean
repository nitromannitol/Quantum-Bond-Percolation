import Mathlib
import QuantumPercolationAudit.Vocabulary.BoxPoles

/- Copied verbatim from `QuantumPercolation/BoxRate.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Filter Set
open scoped Topology
noncomputable section

variable {d : ℕ}

def boxThreshold (m : ℝ) (s : ℕ) := Real.exp (-m * s / 4)

theorem center_mem (x : CellIndex d) {s : ℕ} (hs : 0 < s) : x ∈ centerBox x s := by
  rw [mem_centerBox]
  intro i
  omega

def badBox (ω : Config d) (x : CellIndex d) (a b m : ℝ) (s : ℕ) : Set ℝ :=
  if hs : 0 < s then
    polynomialBad a b (boxPolynomial ω (centerBox x s) ⟨x,center_mem x hs⟩ (boxThreshold m s))
  else ∅

end
end QuantumPercolation
