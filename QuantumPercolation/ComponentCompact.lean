import QuantumPercolation.ComponentSpectral

/-! Compact modes restrict to compact modes and remain dense at algebraic levels. -/
namespace QuantumPercolation
open LatticeProb Module.End ContinuousLinearMap Function
variable {d : ℕ} (ω : Config d) (a : Site d) {E : ℝ}

theorem component_restrict_compact :
    (compactModes (H ω) E).map (restrictTo (cluster ω a)).toLinearMap ≤
      compactModes (compression ω (cluster ω a)) E := by
  unfold compactModes
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨v,⟨hv,he⟩,rfl⟩
  exact ⟨hv.preimage Subtype.val_injective.injOn,restrict_eigen ω a he⟩

theorem component_compact_density (X : Calculus)
    (hc : (compactModes (H ω) E).topologicalClosure = eigenspace (H ω).toLinearMap (E:ℂ)) :
    (compactModes (compression ω (cluster ω a)) E).topologicalClosure =
      eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ) := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ (compactModes_le _ _)
    rw [← (componentResolution ω a X).singleton_range]
    exact (componentResolution ω a X).range_proj_closed _ _
  intro v hv
  apply Submodule.topologicalClosure_mono (component_restrict_compact ω a)
  apply Submodule.topologicalClosure_map (restrictTo _)
  rw [hc]
  exact ⟨_,mem_eigenspace_iff.mpr (extend_eigen ω a (mem_eigenspace_iff.mp hv)),restrict_extend _ _⟩

theorem component_decay {γ : ℝ}
    (h : ∀ u ∈ eigenspace (H ω).toLinearMap (E:ℂ), LatticeDecay id γ u)
    (v : Waves (cluster ω a))
    (hv : v ∈ eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ)) :
    LatticeDecay Subtype.val γ v := by
  obtain ⟨C,hC,hv'⟩ := h _ (mem_eigenspace_iff.mpr (extend_eigen ω a (mem_eigenspace_iff.mp hv)))
  refine ⟨C,hC,fun x => ?_⟩
  have hh := hv' x.val
  rw [← restrictTo_apply (cluster ω a) _ x,restrict_extend] at hh
  exact hh

end QuantumPercolation
