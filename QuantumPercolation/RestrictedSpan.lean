import QuantumPercolation.ComponentSpectral
import QuantumPercolation.Probability.MultiplierPolynomial

/-! The image of any full-lattice spanning family is dense in the projected component. -/
namespace QuantumPercolation
open LatticeProb Set ContinuousLinearMap
variable {d : ℕ} (ω : Config d) (a : Site d) (X : Calculus)

theorem component_calculus {f : ℝ → ℂ} (hf : BorelBounded f) (u : Waves (Site d)) :
    (componentResolution ω a X).apply f hf (restrictTo (cluster ω a) u) =
      restrictTo (cluster ω a) ((latticeResolution X ω).apply f hf u) :=
  X.transport (H_selfAdjoint ω) (compression_selfAdjoint ω (cluster ω a))
    (restrictTo (cluster ω a)) (fun _ => by
      rw [← comp_apply,← component_intertwine,comp_apply]) f hf u

theorem component_projection {I : Set ℝ} (hI : MeasurableSet I) (u : Waves (Site d)) :
    (componentResolution ω a X).proj I hI (restrictTo (cluster ω a) u) =
      restrictTo (cluster ω a) ((latticeResolution X ω).proj I hI u) := by
  rw [← Resolution.indicator_apply_eq_proj,← Resolution.indicator_apply_eq_proj]
  exact component_calculus ω a X (bounded_indicator_const I hI 1) u

theorem component_range {I : Set ℝ} (hI : MeasurableSet I) :
    (LinearMap.range ((latticeResolution X ω).proj I hI).toLinearMap).map
        (restrictTo (cluster ω a)).toLinearMap =
      LinearMap.range ((componentResolution ω a X).proj I hI).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,component_projection ω a X hI v⟩
  rintro _ ⟨v,rfl⟩
  let u := adjoint (restrictTo (cluster ω a)) v
  refine ⟨_,⟨u,rfl⟩,?_⟩
  exact (component_projection ω a X hI u).symm.trans
    (congrArg ((componentResolution ω a X).proj I hI) (restrict_extend _ v))

theorem component_span {I : Set ℝ} (hI : MeasurableSet I) {B : Set (Waves (Site d))}
    (hs : (Submodule.span ℂ B).topologicalClosure =
      LinearMap.range ((latticeResolution X ω).proj I hI).toLinearMap) :
    (Submodule.span ℂ (restrictTo (cluster ω a) '' B)).topologicalClosure =
      LinearMap.range ((componentResolution ω a X).proj I hI).toLinearMap := by
  let J := restrictTo (cluster ω a)
  have he : Submodule.span ℂ (J '' B) = (Submodule.span ℂ B).map J.toLinearMap :=
    (Submodule.map_span J.toLinearMap B).symm
  rw [he]
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_
      ((componentResolution ω a X).range_proj_closed _ _)
    rw [← component_range,← hs]
    exact Submodule.map_mono (Submodule.le_topologicalClosure _)
  rw [← component_range,← hs]
  exact Submodule.topologicalClosure_map J _

end QuantumPercolation
