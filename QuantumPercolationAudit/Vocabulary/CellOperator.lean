import Mathlib
import QuantumPercolationAudit.Vocabulary.CellBoxes
import QuantumPercolationAudit.Vocabulary.Statements

/- Copied verbatim from `QuantumPercolation/CellOperator.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb ContinuousLinearMap
noncomputable section
variable {ι κ : Type} (e : ι ↪ κ)

def collectSites : Waves κ →L[ℂ] Waves ι := maskedPull e (fun _ => true)
def extendSites : Waves ι →L[ℂ] Waves κ := adjoint (collectSites e)

variable {d : ℕ} (ω : Config d)

def oddEmbedding (d : ℕ) : CellIndex d ↪ Site d :=
  (cellEquiv d).toEmbedding.trans (Function.Embedding.subtype IsOddSite)

def oddToLattice : Waves (CellIndex d) →L[ℂ] Waves (Site d) :=
  (adjacencyOp ω).comp (extendSites (oddEmbedding d))

def cellOperator : Waves (CellIndex d) →L[ℂ] Waves (CellIndex d) :=
  (adjoint (oddToLattice ω)).comp (oddToLattice ω)

theorem cellOperator_positive : (cellOperator ω).IsPositive :=
  isPositive_adjoint_comp_self _

theorem cellOperator_selfAdjoint : IsSelfAdjoint (cellOperator ω) :=
  (cellOperator_positive ω).isSelfAdjoint

end
end QuantumPercolation
