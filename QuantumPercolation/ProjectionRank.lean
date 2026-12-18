import QuantumPercolation.SpectralResolution

/-! A single sequence gives infinite rank at every positive cutoff simultaneously. -/
namespace QuantumPercolation
open Filter Set Module.End
open scoped Topology
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι}

def InfiniteEdgeRank (S : Resolution T) : Prop :=
  ∀ η : ℝ, 0 < η → Cardinal.aleph0 ≤
    Module.rank ℂ (LinearMap.range (S.proj (Icc 0 η) measurableSet_Icc).toLinearMap)

theorem infiniteEdgeRank_of_sequence (S : Resolution T) {E : ℕ → ℝ}
    (hl : Tendsto E atTop (𝓝 0)) (hp : ∀ n, 0 < E n)
    (hr : ∀ n, Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace T.toLinearMap (E n:ℂ))) :
    InfiniteEdgeRank S := by
  intro η hη
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hη)).exists
  have he : E n ∈ Icc 0 η := ⟨(hp n).le,le_of_lt hn⟩
  refine (hr n).trans (Submodule.rank_mono ?_)
  rw [← S.singleton_range]
  rintro _ ⟨v,rfl⟩
  refine ⟨S.proj {E n} (measurableSet_singleton _) v,?_⟩
  change S.proj (Icc 0 η) _ (S.proj {E n} _ v) = S.proj {E n} _ v
  rw [← ContinuousLinearMap.comp_apply,S.proj_mul]
  have hset := inter_eq_self_of_subset_right (singleton_subset_iff.mpr he)
  exact congrArg (fun f : Waves ι →L[ℂ] Waves ι => f v) (by congr 1)

end QuantumPercolation
