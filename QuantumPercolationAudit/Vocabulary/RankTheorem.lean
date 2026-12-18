import Mathlib
import QuantumPercolationAudit.Vocabulary.ComponentSpectral
import QuantumPercolationAudit.Vocabulary.Critical
import QuantumPercolationAudit.Vocabulary.ProjectionRank

/- Copied verbatim from `QuantumPercolation/RankTheorem.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Filter Set Module.End LatticeProb MeasureTheory
open scoped Topology
variable {d : ℕ} {p : unitInterval}

def ComponentRank (ω : Config d) (a : Site d) : Prop :=
  (∀ X : Calculus, InfiniteEdgeRank (componentResolution ω a X)) ∧
    ∀ η : ℝ, 0 < η → ∃ E ∈ Ioc 0 η, IsAlgebraic ℚ E ∧
      Cardinal.aleph0 ≤ Module.rank ℂ
        (eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ)) ∧
      ∃ w : Waves (cluster ω a), compression ω (cluster ω a) w = (E:ℂ) • w ∧ w ≠ 0 ∧
        (∀ γ : ℝ, 0 < γ → ¬ LatticeDecay Subtype.val γ w) ∧
        (∀ γ : ℝ, 0 < γ → ¬ GraphDecay ω (cluster ω a) γ w)

end QuantumPercolation
