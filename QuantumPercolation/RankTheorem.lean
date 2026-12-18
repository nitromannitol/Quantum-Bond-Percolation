import QuantumPercolation.ProjectionRank
import QuantumPercolation.Finite.CubeConsequences

/-! Infinite projection ranks and nondecaying algebraic modes arbitrarily near zero. -/
namespace QuantumPercolation
open Filter Set Module.End LatticeProb MeasureTheory
open scoped Topology
variable {d : ℕ} {p : unitInterval}

theorem lattice_rank (hd : 0 < d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∀ᵐ ω ∂bondLaw d p, (∀ X : Calculus, InfiniteEdgeRank (latticeResolution X ω)) ∧
      ∀ η : ℝ, 0 < η → ∃ E ∈ Ioc 0 η, IsAlgebraic ℚ E ∧
        Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace (H ω).toLinearMap (E:ℂ)) ∧
        ∃ w : Waves (Site d), H ω w = (E:ℂ) • w ∧ w ≠ 0 ∧
          ∀ γ : ℝ, 0 < γ → ¬ LatticeDecay id γ w := by
  obtain ⟨E,hl,hE,ha⟩ := Finite.ae_cube_lattice_consequences hd hp hp'
  filter_upwards [ha] with ω hω
  refine ⟨fun X => infiniteEdgeRank_of_sequence _ hl (fun n => (hE n).1) (fun n => (hω n).1),?_⟩
  intro η hη
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hη)).exists
  exact ⟨E n,⟨(hE n).1,le_of_lt hn⟩,(hE n).2,hω n⟩

def ComponentRank (ω : Config d) (a : Site d) : Prop :=
  (∀ X : Calculus, InfiniteEdgeRank (componentResolution ω a X)) ∧
    ∀ η : ℝ, 0 < η → ∃ E ∈ Ioc 0 η, IsAlgebraic ℚ E ∧
      Cardinal.aleph0 ≤ Module.rank ℂ
        (eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ)) ∧
      ∃ w : Waves (cluster ω a), compression ω (cluster ω a) w = (E:ℂ) • w ∧ w ≠ 0 ∧
        (∀ γ : ℝ, 0 < γ → ¬ LatticeDecay Subtype.val γ w) ∧
        (∀ γ : ℝ, 0 < γ → ¬ GraphDecay ω (cluster ω a) γ w)

theorem infinite_cluster_rank (hd : 2 ≤ d) (hp : criticalProbability d < p)
    (hp' : (p:ℝ) < 1) (hu : UniquenessInput d p) :
    ∀ᵐ ω ∂bondLaw d p, UniqueInfinite ω ∧
      ∀ a : Site d, (cluster ω a).Infinite → ComponentRank ω a := by
  obtain ⟨E,hl,hE,ha⟩ := Finite.ae_cube_component_consequences hd hp hp' hu
  filter_upwards [ha,ae_unique_infinite hp hu] with ω hω huniq
  refine ⟨huniq,fun a ha => ?_⟩
  have he := hω a ha
  refine ⟨fun X => infiniteEdgeRank_of_sequence _ hl (fun n => (hE n).1) (fun n => (he n).1),?_⟩
  intro η hη
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hη)).exists
  exact ⟨E n,⟨(hE n).1,le_of_lt hn⟩,(hE n).2,he n⟩

end QuantumPercolation
