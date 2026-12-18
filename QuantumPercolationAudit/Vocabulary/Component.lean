import Mathlib
import QuantumPercolationAudit.Vocabulary.Operator

/- Copied verbatim from `QuantumPercolation/Component.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb ContinuousLinearMap
noncomputable section
variable {d : ℕ} (ω : Config d)

def openGraph : SimpleGraph (Site d) where
  Adj x y := ∃ i, (y = x + unit i ∧ ω (x,i) = true) ∨ (x = y + unit i ∧ ω (y,i) = true)
  symm := ⟨fun _ _ h => h.imp fun _ hi => hi.symm⟩
  loopless := ⟨fun x h => (lattice d).loopless.irrefl x
    (h.imp fun _ hi => hi.imp And.left And.left)⟩

def cluster (a : Site d) : Set (Site d) := {x | (openGraph ω).Reachable a x}

def chemicalDist (x y : Site d) : ℕ := (openGraph ω).dist x y

def restrictTo (s : Set (Site d)) : Waves (Site d) →L[ℂ] Waves s :=
  maskedPull (Function.Embedding.subtype (· ∈ s)) (fun _ => true)

def compression (s : Set (Site d)) : Waves s →L[ℂ] Waves s :=
  (restrictTo s).comp ((H ω).comp (adjoint (restrictTo s)))

theorem compression_selfAdjoint (s : Set (Site d)) : IsSelfAdjoint (compression ω s) := by
  have h : adjoint (H ω) = H ω := H_selfAdjoint ω
  rw [IsSelfAdjoint, compression, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint, h]
  rfl

end
end QuantumPercolation
