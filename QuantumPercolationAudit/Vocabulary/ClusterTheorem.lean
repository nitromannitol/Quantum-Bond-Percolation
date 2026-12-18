import Mathlib
import QuantumPercolationAudit.Vocabulary.GraphMoment
import QuantumPercolationAudit.Vocabulary.Localization
import QuantumPercolationAudit.Vocabulary.RankTheorem

/- Copied verbatim from `QuantumPercolation/ClusterTheorem.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Filter Set Module.End LatticeProb MeasureTheory Function
variable {d L : ℕ} {p : unitInterval} {ω : Config d} {A : ℝ}

structure GraphLocalized (ω : Config d) (a : Site d) (X : Calculus) (ε γ μ : ℝ) : Prop where
  basis : ∃ B : Set (Waves (cluster ω a)), Orthonormal ℂ (fun x : B => x.val) ∧
    (∀ u ∈ B, LatticeDecay Subtype.val γ u ∧ GraphDecay ω (cluster ω a) μ u ∧
      ∃ E ∈ Icc 0 ε, compression ω (cluster ω a) u = (E:ℂ) • u ∧
        (IsAlgebraic ℚ E → (support ⇑u).Finite)) ∧
    (Submodule.span ℂ B).topologicalClosure =
      LinearMap.range ((componentResolution ω a X).proj (Icc 0 ε) measurableSet_Icc).toLinearMap
  transcendental : ∀ E ∈ Icc 0 ε, Transcendental ℚ E →
    FiniteDimensional ℂ (eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ)) ∧
      ∀ u ∈ eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ),
        GraphDecay ω (cluster ω a) μ u

end QuantumPercolation
