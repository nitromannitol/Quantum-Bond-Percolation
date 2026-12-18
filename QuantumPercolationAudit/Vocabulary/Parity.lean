import Mathlib
import QuantumPercolationAudit.Vocabulary.Model

/- Copied verbatim from `QuantumPercolation/Parity.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation

open LatticeProb
variable {d : ℕ}

def IsOddSite (x : Site d) : Prop := (∑ i, x i) % 2 = 1

instance (x : Site d) : Decidable (IsOddSite x) := by
  unfold IsOddSite
  infer_instance

abbrev OddSite (d : ℕ) := {x : Site d // IsOddSite x}

theorem sum_unit (i : Fin d) : ∑ j, unit i j = 1 := by
  simp [unit, Pi.single_apply]

@[simp] theorem odd_add_unit (x : Site d) (i : Fin d) :
    IsOddSite (x + unit i) ↔ ¬ IsOddSite x := by
  simp only [IsOddSite, Pi.add_apply, Finset.sum_add_distrib, sum_unit]
  omega

end QuantumPercolation
