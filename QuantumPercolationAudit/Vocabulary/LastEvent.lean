import Mathlib
import QuantumPercolationAudit.Vocabulary.Statements

/- Copied verbatim from `QuantumPercolation/LastEvent.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Filter MeasureTheory Set
noncomputable section
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] (A : ℕ → Set Ω) (L : ℕ)

def eventIndex (n : ℕ) (ω : Ω) : ℕ := if ω ∈ A n then n else 0

def lastEvent (ω : Ω) : ℕ := max L (⨆ n, eventIndex A n ω)

omit [MeasurableSpace Ω] in

omit [MeasurableSpace Ω] in

end
end QuantumPercolation
