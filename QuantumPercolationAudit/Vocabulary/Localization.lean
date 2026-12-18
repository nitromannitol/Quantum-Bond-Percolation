import Mathlib
import QuantumPercolationAudit.Vocabulary.ComponentSpectral

/- Copied verbatim from `QuantumPercolation/Localization.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb Set Module.End Function
noncomputable section
variable {ι : Type} {d : ℕ} {T : Waves ι →L[ℂ] Waves ι}

structure Localized (S : Resolution T) (e : ι → Site d) (ε γ : ℝ) : Prop where
  basis : ∃ B : Set (Waves ι), Orthonormal ℂ (fun x : B => x.val) ∧
    (∀ u ∈ B, LatticeDecay e γ u ∧ ∃ E ∈ Icc 0 ε, T u = (E:ℂ) • u ∧
      (IsAlgebraic ℚ E → (support ⇑u).Finite)) ∧
    (Submodule.span ℂ B).topologicalClosure =
      LinearMap.range (S.proj (Icc 0 ε) measurableSet_Icc).toLinearMap
  compact : ∀ E ∈ Icc 0 ε, IsAlgebraic ℚ E →
    (compactModes T E).topologicalClosure = eigenspace T.toLinearMap (E:ℂ)
  transcendental : ∀ E ∈ Icc 0 ε, Transcendental ℚ E →
    FiniteDimensional ℂ (eigenspace T.toLinearMap (E:ℂ)) ∧
      ∀ u ∈ eigenspace T.toLinearMap (E:ℂ), LatticeDecay e γ u

end
end QuantumPercolation
