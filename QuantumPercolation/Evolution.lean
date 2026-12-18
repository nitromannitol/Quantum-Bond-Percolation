import QuantumPercolation.Dynamics
import QuantumPercolation.RankTheorem

/-! A common deterministic dyadic scale for the lattice basis, dynamics and expectation. -/
namespace QuantumPercolation
open LatticeProb MeasureTheory Set
variable {d L : ℕ} {p : unitInterval} {ω : Config d}

theorem EdgeEvent.evolution (h : EdgeEvent p L ω) (hm : 0 < edgeRate d p) (X : Calculus) :
    let γ := edgeRate d p / 128
    let I := Icc 0 (edgeWidth d L)
    ∀ t : ℝ, let f := restrictedPhase I t
             let hf := (admissible_phase (show MeasurableSet I from measurableSet_Icc) t).bounded
             (∀ x y, ‖(latticeResolution X ω).apply f hf (delta y) x‖ ≤
               Real.exp (γ*edgeRadius p L ω x) * Real.exp (-γ*latticeDist x y)) ∧
             ∀ a, ∀ x y : cluster ω a, ‖(componentResolution ω a X).apply f hf (delta y) x‖ ≤
               Real.exp (γ*edgeRadius p L ω x) * Real.exp (-γ*latticeDist x.val y.val) :=
  fun t => h.multipliers hm X (admissible_phase measurableSet_Icc t)

theorem dynamical_localization (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∃ n : ℕ, let L := 2^n
             let ε := edgeWidth d L
             let γ := edgeRate d p / 128
             let I := Icc 0 ε
             0 < ε ∧ 0 < γ ∧ uniformMoment (bondLaw d p) (edgeRadius p L) (1/4) ∧
             (∀ᵐ ω ∂bondLaw d p, EdgeEvent p L ω ∧ ∀ X : Calculus,
               Localized (latticeResolution X ω) id ε γ ∧ InfiniteEdgeRank (latticeResolution X ω) ∧
               ∀ a, Localized (componentResolution ω a X) Subtype.val ε γ) ∧
             ∀ X : Calculus,
               ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ x y : Site d,
                 Integrable (fun ω => (latticeResolution X ω).envelope I x y) (bondLaw d p) ∧
                 (∫ ω, (latticeResolution X ω).envelope I x y ∂bondLaw d p) ≤
                   K * Real.exp (-k * (latticeDist x y : ℝ)^stretch d) := by
  have hd' : 0 < d := by omega
  obtain ⟨n,hε,hγ,hR,ha⟩ := lattice_localization hd hp hp'
  refine ⟨n,hε,hγ,hR,?_,?_⟩
  · filter_upwards [ha,lattice_rank hd' hp hp'] with ω hω hr
    exact ⟨hω.1,fun X => ⟨(hω.2 X).1,hr.1 X,(hω.2 X).2⟩⟩
  intro X
  exact integral_lattice_envelope X X.support measurableSet_Icc hd' _ (by norm_num) hγ hR
    (ha.mono fun ω hω => hω.1.envelope X)

end QuantumPercolation
