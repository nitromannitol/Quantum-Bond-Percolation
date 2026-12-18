import QuantumPercolation.GraphDecay
import QuantumPercolation.RankTheorem

/-! Theorem 1.2, with the same cutoff as Theorem 1.1 and explicit inputs X1–X3. -/
namespace QuantumPercolation
open Filter Set Module.End LatticeProb MeasureTheory Function
variable {d L : ℕ} {p : unitInterval} {ω : Config d} {A : ℝ}

structure GraphLocalized (ω : Config d) (a : Site d) (X : Calculus) (ε γ μ : ℝ) : Prop where
  basis : ∃ B : Set (Waves (cluster ω a)), Orthonormal ℂ (fun x : B => x.val) ∧
    (∀ u ∈ B, LatticeDecay Subtype.val γ u ∧ GraphDecay ω (cluster ω a) μ u ∧
      ∃ E ∈ Icc 0 ε, compression ω (cluster ω a) u = (E:ℂ) • u ∧
        (IsAlgebraic ℚ E → (support ⇑u).Finite)) ∧
    (Submodule.span ℂ B).topologicalClosure =
      LinearMap.range ((componentResolution ω a X).proj (Icc 0 ε) measurableSet_Icc).toLinearMap
  transcendental : ∀ E ∈ Icc 0 ε, Transcendental ℚ E →
    FiniteDimensional ℂ (eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ)) ∧
      ∀ u ∈ eigenspace (compression ω (cluster ω a)).toLinearMap (E:ℂ),
        GraphDecay ω (cluster ω a) μ u

theorem PathComparison.localized (hb : PathComparison A ω) (hA : 0 < A)
    {ε γ : ℝ} (hg : 0 < γ) {a : Site d} {X : Calculus}
    (h : Localized (componentResolution ω a X) Subtype.val ε γ) :
    GraphLocalized ω a X ε γ (γ/A) := by
  have hd (u : Waves (cluster ω a)) (hu : LatticeDecay Subtype.val γ u) :
      GraphDecay ω (cluster ω a) (γ/A) u :=
    ⟨⟨a,mem_cluster_self ω a⟩,hb.graph_decay hA hg hu _⟩
  obtain ⟨B,hB,hm,hs⟩ := h.basis
  refine ⟨⟨B,hB,fun u hu => ⟨(hm u hu).1,hd u (hm u hu).1,(hm u hu).2⟩,hs⟩,?_⟩
  intro E hE ht
  obtain ⟨hf,he⟩ := h.transcendental E hE ht
  exact ⟨hf,fun u hu => hd u (he u hu)⟩

theorem infinite_cluster_localization (hd : 2 ≤ d) (hp : criticalProbability d < p)
    (hp' : (p:ℝ) < 1) (hu : UniquenessInput d p) (hx : ChemicalInput d p) :
    ∃ (n : ℕ) (a₀ k : ℝ), let L := 2^n
                         let A := a₀*d
                         let γ := edgeRate d p/128
                         1 ≤ a₀ ∧ 0 < k ∧ 0 < edgeWidth d L ∧ 0 < γ ∧ 0 < γ/A ∧
                         uniformMoment (bondLaw d p) (edgeRadius p L) (1/4) ∧
                         uniformMoment (bondLaw d p) (graphRadius A (edgeRadius p L)) k ∧
                         ∀ᵐ ω ∂bondLaw d p, UniqueInfinite ω ∧ PathComparison A ω ∧
                           (∀ a, (cluster ω a).Infinite → ComponentRank ω a) ∧
                           EdgeEvent p L ω ∧ ∀ X : Calculus,
                             Localized (latticeResolution X ω) id (edgeWidth d L) γ ∧
                             ∀ a, Localized (componentResolution ω a X) Subtype.val (edgeWidth d L) γ ∧
                               GraphLocalized ω a X (edgeWidth d L) γ (γ/A) ∧
                               ∀ x y : cluster ω a,
                                 (componentResolution ω a X).envelope (Icc 0 (edgeWidth d L)) x y ≤
                                   Real.exp (γ/A * (graphRadius A (edgeRadius p L) ω x -
                                     chemicalDist ω x y)) := by
  have hd' : 0 < d := by omega
  have hm := edgeRate_pos hd' (supercritical_pos hp) hp'
  obtain ⟨n,hε,hγ,hR,he⟩ := lattice_localization hd (supercritical_pos hp) hp'
  obtain ⟨a,c,C,ha,hc,hM,hb⟩ := hx.comparison
  have hA := one_le_mul_of_one_le_of_one_le ha (show (1:ℝ) ≤ d by exact_mod_cast hd')
  have hA' := zero_lt_one.trans_le hA
  refine ⟨n,a,graphMomentRate (a*d) c,ha,graphMomentRate_pos hA hc,hε,hγ,div_pos hγ hA',
    hR,graph_uniformMoment hd' hA hc hR hM,?_⟩
  filter_upwards [he,hb,infinite_cluster_rank hd hp hp' hu] with ω hω hpath hr
  refine ⟨hr.1,hpath,hr.2,hω.1,fun X => ⟨(hω.2 X).1,fun b => ?_⟩⟩
  have hl := (hω.2 X).2 b
  exact ⟨hl,hpath.localized hA' hγ hl,hpath.envelope hA' hm hω.1 X b⟩

end QuantumPercolation
