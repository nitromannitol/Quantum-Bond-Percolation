import Mathlib
import QuantumPercolationAudit.Vocabulary.BoxRate
import QuantumPercolationAudit.Vocabulary.Critical
import QuantumPercolationAudit.Vocabulary.Finite.CubePrescription

/- Copied verbatim from `QuantumPercolation/ChemicalInput.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open MeasureTheory Filter LatticeProb Set
noncomputable section
variable {d : ℕ} {p : unitInterval}

def latticeOne (x : Site d) := ∑ i, (x i).natAbs

def detour (x y : Site d) (r : ℝ) : Set (Config d) :=
  {ω | y ∈ cluster ω x ∧ r < chemicalDist ω x y}

def detourRate (p : unitInterval) (a : ℝ) (y : Site d) : EReal :=
  let q := (bondLaw d p).real (detour 0 y (a*latticeOne y))
  if q = 0 then ⊥ else ((Real.log q / latticeOne y : ℝ) : EReal)

/-- X2, Theorem 1.1 (1.3) of Antal and Pisztora. -/
def ChemicalInput (d : ℕ) (p : unitInterval) : Prop :=
  ∃ a : ℝ, 1 ≤ a ∧ limsup (detourRate (d := d) p a) (comap latticeOne atTop) < 0

end
end QuantumPercolation
