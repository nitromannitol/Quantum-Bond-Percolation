import QuantumPercolation.EdgeModes
import QuantumPercolation.LatticeSeries

/-! Compression, eigenvector transfer and Borel calculus on every component. -/
namespace QuantumPercolation
open LatticeProb Set Module.End ContinuousLinearMap
noncomputable section
variable {d : ℕ} (ω : Config d) (a : Site d)

def componentResolution (X : Calculus) :=
  X.resolve (compression ω (cluster ω a)) (compression_selfAdjoint ω _)

theorem component_extend :
    (adjoint (restrictTo (cluster ω a))).comp (compression ω (cluster ω a)) =
      (H ω).comp (adjoint (restrictTo (cluster ω a))) := by
  have h := congrArg (fun T => adjoint T) (component_intertwine ω a)
  have hH : adjoint (H ω) = H ω := H_selfAdjoint ω
  have hC : adjoint (compression ω (cluster ω a)) = compression ω (cluster ω a) :=
    compression_selfAdjoint ω _
  simp only [adjoint_comp,hH,hC] at h
  exact h.symm

theorem restrict_eigen {E : ℝ} {u : Waves (Site d)} (hu : H ω u = (E:ℂ) • u) :
    compression ω (cluster ω a) (restrictTo (cluster ω a) u) =
      (E:ℂ) • restrictTo (cluster ω a) u := by
  rw [← comp_apply,← component_intertwine,comp_apply,hu,map_smul]

theorem extend_eigen {E : ℝ} {v : Waves (cluster ω a)}
    (hv : compression ω (cluster ω a) v = (E:ℂ) • v) :
    H ω (adjoint (restrictTo (cluster ω a)) v) =
      (E:ℂ) • adjoint (restrictTo (cluster ω a)) v := by
  rw [← comp_apply,← component_extend,comp_apply,hv,map_smul]

theorem component_multiplier (X : Calculus) {f : ℝ → ℂ} (hf : BorelBounded f)
    (x y : cluster ω a) :
    (componentResolution ω a X).apply f hf (delta y) x =
      (latticeResolution X ω).apply f hf (delta y.val) x.val := by
  rw [← restrict_delta]
  have he := X.transport (H_selfAdjoint ω) (compression_selfAdjoint ω (cluster ω a))
    (restrictTo (cluster ω a)) (fun u => by
      rw [← comp_apply,← component_intertwine,comp_apply]) f hf (delta y.val)
  exact congrArg (fun v : Waves (cluster ω a) => v x) he

theorem component_envelope (X : Calculus) (I : Set ℝ) (x y : cluster ω a) :
    (componentResolution ω a X).envelope I x y =
      (latticeResolution X ω).envelope I x.val y.val := by
  unfold Resolution.envelope
  exact iSup_congr fun f => congrArg norm (component_multiplier ω a X f.property.bounded x y)

theorem component_finite {E : ℝ}
    (hf : FiniteDimensional ℂ (eigenspace (H ω).toLinearMap (E:ℂ))) :
    FiniteDimensional ℂ (eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ)) := by
  let V := eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ)
  let W := eigenspace (H ω).toLinearMap (E:ℂ)
  let J := adjoint (restrictTo (cluster ω a))
  let f : V →ₗ[ℂ] W := (J.toLinearMap.domRestrict V).codRestrict W fun v =>
    mem_eigenspace_iff.mpr (extend_eigen ω a (mem_eigenspace_iff.mp v.property))
  apply FiniteDimensional.of_injective f
  intro v w h
  apply Subtype.ext
  have he : J v.val = J w.val := congrArg Subtype.val h
  exact (restrict_extend _ v.val).symm.trans ((congrArg (restrictTo _) he).trans (restrict_extend _ _))

end
end QuantumPercolation
