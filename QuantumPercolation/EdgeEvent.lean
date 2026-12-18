import QuantumPercolation.Multiscale
import QuantumPercolation.LatticeMoment
import QuantumPercolation.CellFinite
import QuantumPercolation.Finite.GeneralizedDecay

/-! A single almost-sure edge event obtained from independent bonds. -/
namespace QuantumPercolation
open Filter MeasureTheory LatticeProb Set Module.End Finite
noncomputable section
variable {d L : ℕ} {p : unitInterval}

def edgeRate (d : ℕ) (p : unitInterval) := initialRate d p / 2

def edgeCellRadius (p : unitInterval) (L : ℕ) (x : CellIndex d) :=
  cellRadius x (gammaTop d - ((L:ℝ)^5)⁻¹) (gammaTop d) (edgeRate d p) L

def edgeRadius (p : unitInterval) (L : ℕ) (ω : Config d) (x : Site d) : ℝ :=
  latticeRadius (fun i => edgeCellRadius p L i ω) x

structure EdgeEvent (p : unitInterval) (L : ℕ) (ω : Config d) : Prop where
  envelope : ∀ (X : Calculus) (x y : Site d),
    (latticeResolution X ω).envelope (Icc 0 (edgeWidth d L)) x y ≤
      Real.exp (-(edgeRate d p/128) * max ((latticeDist x y:ℝ) - edgeRadius p L ω x) 0)
  compact : ∀ z ∈ squaredWindow d L, IsAlgebraic ℚ z → ∀ _S : Resolution (cellOperator ω),
    (compactModes (cellOperator ω) z).topologicalClosure =
      eigenspace (cellOperator ω).toLinearMap (z:ℂ)
  finite : ∀ _S : Resolution (cellOperator ω), ∀ z ∈ squaredWindow d L,
    Transcendental ℚ z → FiniteDimensional ℂ (eigenspace (cellOperator ω).toLinearMap (z:ℂ))
  generalized : ∀ z ∈ squaredWindow d L, Transcendental ℚ z → ∀ u : CellIndex d → ℂ,
    (∀ i, cellPointAction ω u i = (z:ℂ)*u i) → CellPolynomialBounded u →
    ∀ i, u i ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∀ j, ‖u j‖ ≤ C * Real.exp (-(edgeRate d p/64) * cellDist i j)

theorem edgeRate_pos (hd : 0 < d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    0 < edgeRate d p := half_pos (initialRate_bounds hd hp hp').1

theorem eventually_edge_event (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∀ᶠ L : ℕ in atTop, uniformMoment (bondLaw d p) (edgeRadius p L) (1/4) ∧
      ∀ᵐ ω ∂bondLaw d p, EdgeEvent p L ω := by
  have hd' : 0 < d := by omega
  have hm := edgeRate_pos hd' hp hp'
  filter_upwards [fixed_energy hd hp hp',ae_cell_decay p hd' hm,eventually_ge_atTop 2]
    with L hf he hL
  let a := gammaTop d - ((L:ℝ)^5)⁻¹
  let b := gammaTop d
  obtain ⟨C,hC⟩ := cellRadius_moment p hd' hL (a := a) (b := b) (m := edgeRate d p)
    hf (by norm_num : (1/2:ℝ) < 1)
  refine ⟨lattice_uniformMoment hd' (edgeCellRadius p L) (fun _ => measurable_cellRadius _ _ _ _ _) hC,?_⟩
  have hcomp := ae_compact_density (P := bondLaw d p) (a := a) (b := b) hd' hm
    (fun z hz x => (eventually_ge_atTop L).mono fun s hs => hf s hs x z hz)
  filter_upwards [he a b hf,hcomp,ae_disjoint_beyond p hd' hL (a := a) (b := b)
    (m := edgeRate d p) hf] with ω hω hc hdisj
  refine ⟨fun X => lattice_envelope X ω hd (by omega) hm (fun i => edgeCellRadius p L i ω)
    (hω (cellResolution X ω)),hc,?_,?_⟩
  · intro S z hz ht
    exact cell_finite_multiplicity S hd' hm ht hz (fun i => ⟨_,hdisj i⟩)
  · intro z hz ht u hu hpoly i hi
    exact generalized_decay_of_distant_good_pairs hd' ω hm hz ht hu hpoly i hi (hdisj i)

end
end QuantumPercolation
