import QuantumPercolation.Operator

/-! Explicit X3 interface for a bounded self-adjoint operator on complex ℓ².
The spectral theorem is a parameter. No estimate specific to the model is included. -/

namespace QuantumPercolation
open MeasureTheory Set
open scoped Function
noncomputable section

/-- Bounded complex Borel functions on the real line. -/
def BorelBounded (f : ℝ → ℂ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C

def Admissible (I : Set ℝ) (f : ℝ → ℂ) : Prop :=
  Measurable f ∧ (∀ t, ‖f t‖ ≤ 1) ∧ ∀ t ∉ I, f t = 0

theorem Admissible.bounded {I : Set ℝ} {f : ℝ → ℂ} (h : Admissible I f) :
    BorelBounded f := ⟨h.1, 1, h.2.1⟩

variable {ι : Type}

/-- The projection and integral laws used from Teschl, Theorems 3.1 and 3.7 (X3).
All measurable sets and functions here carry a proof of their domain condition. -/
structure Resolution (T : Waves ι →L[ℂ] Waves ι) where
  selfAdjoint : IsSelfAdjoint T
  apply : ∀ f : ℝ → ℂ, BorelBounded f → (Waves ι →L[ℂ] Waves ι)
  proj : ∀ s : Set ℝ, MeasurableSet s → (Waves ι →L[ℂ] Waves ι)
  mass : Waves ι → Measure ℝ
  finite : ∀ u, IsFiniteMeasure (mass u)
  represents : ∀ u, inner ℂ u (T u) = ∫ t : ℝ, (t : ℂ) ∂mass u
  integral : ∀ f hf u, inner ℂ u (apply f hf u) = ∫ t, f t ∂mass u
  add : ∀ (f g : ℝ → ℂ) hf hg hfg, apply (fun t => f t + g t) hfg = apply f hf + apply g hg
  mul : ∀ (f g : ℝ → ℂ) hf hg hfg, apply (fun t => f t * g t) hfg = (apply f hf).comp (apply g hg)
  mass_proj : ∀ u s hs, (mass u).real s = ‖proj s hs u‖ ^ 2
  proj_adjoint : ∀ s hs, IsSelfAdjoint (proj s hs)
  proj_mul : ∀ s t hs ht, (proj s hs).comp (proj t ht) = proj (s ∩ t) (hs.inter ht)
  singleton_range : ∀ t : ℝ, LinearMap.range (proj {t} (measurableSet_singleton t)).toLinearMap =
    Module.End.eigenspace T.toLinearMap (t : ℂ)
  simple : ∀ (α : Type) [Fintype α] (A : α → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (c : α → ℂ) (hf : BorelBounded (fun t => ∑ i, (A i).indicator (fun _ => c i) t)),
    apply _ hf = ∑ i, c i • proj (A i) (ha i)
  norm_le : ∀ f hf (C : ℝ), (∀ t, ‖f t‖ ≤ C) → ‖apply f hf‖ ≤ C
  adjoint : ∀ f hf hg, ContinuousLinearMap.adjoint (apply f hf) =
    apply (fun t => star (f t)) hg
  eigen : ∀ f hf (u : Waves ι) (t : ℝ), T u = (t : ℂ) • u → apply f hf u = f t • u
  shift : ∀ (f g : ℝ → ℂ) hf hg (t : ℝ),
    (∀ z : ℝ, f z = g z * ((z : ℂ) - t)) →
    ∀ u, apply f hf u = apply g hg (T u - (t : ℂ) • u)

namespace Resolution
variable {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T) [DecidableEq ι]

def envelope (I : Set ℝ) (x y : ι) : ℝ :=
  ⨆ f : {f // Admissible I f}, ‖S.apply f.val f.property.bounded (delta y) x‖

theorem entry_le_one {I : Set ℝ} {f : ℝ → ℂ} (hf : Admissible I f) (x y : ι) :
    ‖S.apply f hf.bounded (delta y) x‖ ≤ 1 := by
  refine (lp.norm_apply_le_norm (by norm_num) _ _).trans ?_
  refine ((S.apply f hf.bounded).le_of_opNorm_le (S.norm_le f _ 1 hf.2.1) _).trans ?_
  simp [delta, lp.norm_single (by norm_num : 0 < (2 : ENNReal))]

theorem entry_le_envelope {I : Set ℝ} {f : ℝ → ℂ} (hf : Admissible I f) (x y : ι) :
    ‖S.apply f hf.bounded (delta y) x‖ ≤ S.envelope I x y :=
  le_ciSup (f := fun g : {g // Admissible I g} =>
    ‖S.apply g.val g.property.bounded (delta y) x‖)
    ⟨1, forall_mem_range.mpr fun g => S.entry_le_one g.property x y⟩ ⟨f,hf⟩

theorem envelope_le_one (I : Set ℝ) (x y : ι) : S.envelope I x y ≤ 1 := by
  haveI : Nonempty {f // Admissible I f} := ⟨⟨fun _ => 0, measurable_const, by simp⟩⟩
  exact ciSup_le fun f => S.entry_le_one f.property x y

end Resolution
end
end QuantumPercolation
