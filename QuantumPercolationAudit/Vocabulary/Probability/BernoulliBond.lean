import Mathlib
import QuantumPercolationAudit.Vocabulary.Parity

/- Copied verbatim from `QuantumPercolation/Probability/BernoulliBond.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

open MeasureTheory ProbabilityTheory

namespace QuantumPercolation

/-- The product law on unoriented nearest-neighbor lattice bonds. -/
noncomputable def bondLaw (d : ℕ) (p : unitInterval) : Measure (Config d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

/-- Directions of incident bonds at an odd site. A true sign points in the
positive coordinate direction. -/
abbrev StarDirection (d : ℕ) := Fin d × Bool

abbrev Star (d : ℕ) := StarDirection d → Bool

/-- Within one odd star all 2d bonds are independent. -/
noncomputable def starLaw (d : ℕ) (p : unitInterval) : Measure (Star d) :=
  Measure.infinitePi (fun _ : StarDirection d => bernoulliMeasure true false p)

instance (d : ℕ) (p : unitInterval) : IsProbabilityMeasure (starLaw d p) := by
  unfold starLaw
  infer_instance

end QuantumPercolation
