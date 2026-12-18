import Mathlib
import QuantumPercolationAudit.Vocabulary.BadShell
import QuantumPercolationAudit.Vocabulary.CompactDensity
import QuantumPercolationAudit.Vocabulary.LastEvent

/- Copied verbatim from `QuantumPercolation/ShellSeries.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Filter MeasureTheory Set
noncomputable section

variable {d : ℕ}

def shellEvent (x : CellIndex d) (a b m : ℝ) (L s : ℕ) : Set (Config d) :=
  if L ≤ s then badShell x a b m s else ∅

def cellRadius (x : CellIndex d) (a b m : ℝ) (L : ℕ) :=
  lastEvent (shellEvent x a b m L) L

variable (p : unitInterval) (hd : 0 < d) {a b m : ℝ} {L : ℕ} (hL : 2 ≤ L)
  (hfix : ∀ s : ℕ, L ≤ s → ∀ w : CellIndex d, ∀ t ∈ Icc a b,
    (bondLaw d p).real {ω | t ∈ badBox ω w a b m s} ≤ Real.exp (-((s : ℝ)^stretch d)))
include hd hL hfix

end
end QuantumPercolation
