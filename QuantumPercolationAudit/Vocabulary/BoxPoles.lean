import Mathlib
import QuantumPercolationAudit.Vocabulary.BoxLevels
import QuantumPercolationAudit.Vocabulary.SpectralPoles

/- Copied verbatim from `QuantumPercolation/BoxPoles.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open scoped Classical
noncomputable section
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d)) (x : Q)

def extendedLevel (t : ℝ) := extendSites (boxInclusion Q) (boxLevel ω Q x t)

def boxTrace (t : ℝ) (j : innerBoundary Q) : ℝ :=
  (extendedLevel ω Q x t j.val).re

def visible (t : ℝ) := ∃ j, boxTrace ω Q x t j ≠ 0

def boxPoles := (levels (boxMatrix_symmetric ω Q)).filter (visible ω Q x)
def boxPolynomial (τ : ℝ) := boundaryPolynomial (boxPoles ω Q x) (boxTrace ω Q x) τ

end
end QuantumPercolation
