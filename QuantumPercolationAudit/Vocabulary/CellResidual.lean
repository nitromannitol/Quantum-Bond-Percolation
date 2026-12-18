import Mathlib
import QuantumPercolationAudit.Vocabulary.CellOperator

/- Copied verbatim from `QuantumPercolation/CellResidual.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d))

def boxInclusion : Q ↪ CellIndex d := Function.Embedding.subtype (· ∈ Q)

def boxOperator : Waves Q →L[ℂ] Waves Q :=
  (collectSites (boxInclusion Q)).comp ((cellOperator ω).comp (extendSites (boxInclusion Q)))

theorem boxOperator_selfAdjoint : IsSelfAdjoint (boxOperator ω Q) := by
  have h : adjoint (cellOperator ω) = cellOperator ω := cellOperator_selfAdjoint ω
  rw [IsSelfAdjoint, boxOperator, star_eq_adjoint, extendSites, adjoint_comp, adjoint_comp,
    adjoint_adjoint, h]
  rfl

end
end QuantumPercolation
