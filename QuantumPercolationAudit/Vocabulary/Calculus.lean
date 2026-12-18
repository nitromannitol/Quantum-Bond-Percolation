import Mathlib
import QuantumPercolationAudit.Vocabulary.SpectralResolution

/- Copied verbatim from `QuantumPercolation/Calculus.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
noncomputable section

def spectralQuadratic (a b c t : ℝ) := a * t^2 + b * t + c

/-- The bounded Borel calculus with the pushforward and reducing-subspace
rules of X3 (Teschl 3.1, 3.7). The polynomial has degree at most two. -/
structure Calculus where
  resolve : ∀ {ι : Type} [Countable ι] (T : Waves ι →L[ℂ] Waves ι),
    IsSelfAdjoint T → Resolution T
  intertwine : ∀ {ι κ : Type} [Countable ι] [Countable κ]
    {T : Waves ι →L[ℂ] Waves ι} {B : Waves κ →L[ℂ] Waves κ}
    (hT : IsSelfAdjoint T) (hB : IsSelfAdjoint B)
    (J : Waves ι →L[ℂ] Waves κ) (a b c : ℝ),
    (∀ u, B (J u) = J ((a:ℂ) • T (T u) + (b:ℂ) • T u + (c:ℂ) • u)) →
    ∀ (f : ℝ → ℂ) hf hg (u : Waves ι),
      (resolve B hB).apply f hf (J u) =
        J ((resolve T hT).apply (f ∘ spectralQuadratic a b c) hg u)

end
end QuantumPercolation
