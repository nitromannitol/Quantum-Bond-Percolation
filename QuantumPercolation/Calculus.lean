import QuantumPercolation.SpectralResolution

/-! The change of variables part of X3. The interface is uniform over
countable index types and contains no random or lattice operators. -/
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

theorem Calculus.transport (X : Calculus)
    {ι κ : Type} [Countable ι] [Countable κ]
    {T : Waves ι →L[ℂ] Waves ι} {B : Waves κ →L[ℂ] Waves κ}
    (hT : IsSelfAdjoint T) (hB : IsSelfAdjoint B)
    (J : Waves ι →L[ℂ] Waves κ) (h : ∀ u, B (J u) = J (T u))
    (f : ℝ → ℂ) (hf : BorelBounded f) (u : Waves ι) :
    (X.resolve B hB).apply f hf (J u) = J ((X.resolve T hT).apply f hf u) := by
  have he : f ∘ spectralQuadratic 0 1 0 = f := by ext t; simp [spectralQuadratic]
  have hh := X.intertwine hT hB J 0 1 0 (by simpa using h) f hf (he.symm ▸ hf) u
  simpa only [he] using hh

end
end QuantumPercolation
