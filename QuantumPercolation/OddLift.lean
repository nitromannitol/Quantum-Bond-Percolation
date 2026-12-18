import QuantumPercolation.OddEigen
import QuantumPercolation.CompactDensity

/-! Continuous reconstruction of a low energy mode from its odd restriction. -/
namespace QuantumPercolation
open LatticeProb Module.End Function
noncomputable section
variable {d : ℕ} (ω : Config d) {E : ℝ}

def liftOdd (E : ℝ) : Waves (CellIndex d) →L[ℂ] Waves (Site d) :=
  extendSites (oddEmbedding d) + (2*(d:ℂ)-(E:ℂ))⁻¹ • oddToLattice ω

theorem liftOdd_apply (E : ℝ) (v : Waves (CellIndex d)) :
    ⇑(liftOdd ω E v) = reconstruct ω (2*(d:ℂ)-(E:ℂ)) (extendSites (oddEmbedding d) v) := by
  funext x
  change extendSites (oddEmbedding d) v x + _ * adjacencyOp ω _ x = _
  rw [adjacencyOp_apply]
  rfl

theorem liftOdd_collect (h : E < 2*d) {u : Waves (Site d)}
    (hu : u ∈ eigenspace (H ω).toLinearMap (E:ℂ)) :
    liftOdd ω E (collectSites (oddEmbedding d) u) = u := by
  apply lp.ext
  rw [liftOdd_apply,extend_collect_odd]
  exact (odd_reduction ω ((solution_iff ω u E).mp (eigen_pointwise.mp hu)) (edge_gap h)).2

theorem liftOdd_eigen (h : E < 2*d) {v : Waves (CellIndex d)}
    (hv : cellOperator ω v = (squaredEnergy d E:ℂ) • v) :
    H ω (liftOdd ω E v) = (E:ℂ) • liftOdd ω E v := by
  have hh := extend_square ω v
  rw [hv,map_smul] at hh
  have ha (u : Waves (Site d)) : ⇑(adjacencyOp ω u) = adjacency ω u := funext (adjacencyOp_apply ω u)
  have he := congrArg (fun u : Waves (Site d) => ⇑u) hh
  simp only [ha,lp.coeFn_smul,squaredEnergy,Complex.ofReal_pow,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] at he
  have hm : liftOdd ω E v ∈ eigenspace (H ω).toLinearMap (E:ℂ) := by
    rw [eigen_pointwise,solution_iff,liftOdd_apply]
    exact adjacency_reconstruct ω (fun x => congrFun he x) (edge_gap h)
  exact mem_eigenspace_iff.mp hm

theorem liftOdd_compact (h : E < 2*d) :
    (compactModes (cellOperator ω) (squaredEnergy d E)).map (liftOdd ω E).toLinearMap ≤
      compactModes (H ω) E := by
  unfold compactModes
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨v,⟨hv,he⟩,rfl⟩
  refine ⟨?_,liftOdd_eigen ω h he⟩
  change (support ⇑(liftOdd ω E v)).Finite
  rw [liftOdd_apply]
  apply finite_support_reconstruct
  refine (hv.image (oddEmbedding d)).subset ?_
  intro x hx
  by_cases hi : x ∈ Set.range (oddEmbedding d)
  · obtain ⟨i,rfl⟩ := hi
    exact ⟨i,fun hn => hx ((extendSites_apply _ _ _).trans hn),rfl⟩
  exact (hx (extendSites_zero _ _ hi)).elim

theorem lattice_compact_density (S : Resolution (H ω)) (h : E < 2*d)
    (hc : (compactModes (cellOperator ω) (squaredEnergy d E)).topologicalClosure =
      eigenspace (cellOperator ω).toLinearMap (squaredEnergy d E:ℂ)) :
    (compactModes (H ω) E).topologicalClosure = eigenspace (H ω).toLinearMap (E:ℂ) := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ (compactModes_le _ _)
    rw [← S.singleton_range]
    exact S.range_proj_closed _ _
  intro u hu
  apply Submodule.topologicalClosure_mono (liftOdd_compact ω h)
  apply Submodule.topologicalClosure_map (liftOdd ω E)
  rw [hc]
  exact ⟨_,collect_mem_eigenspace h hu,liftOdd_collect ω h hu⟩

end
end QuantumPercolation
