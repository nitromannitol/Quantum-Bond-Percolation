import QuantumPercolation.OddGrowth
import QuantumPercolation.OddLift

/-! Simultaneous algebraic and transcendental conclusions on the full lattice. -/
namespace QuantumPercolation
open LatticeProb Set Module.End Finite
variable {d L : ℕ} {p : unitInterval} {ω : Config d}
  {E : ℝ}

theorem EdgeEvent.generalized_decay (hev : EdgeEvent p L ω) (hd : 2 ≤ d)
    (hL : 1 ≤ L) (hm : 0 < edgeRate d p) (hE : E ∈ Icc 0 (edgeWidth d L))
    (ht : Transcendental ℚ E) {u : Site d → ℂ}
    (hu : ∀ x, hamiltonian ω u x = (E:ℂ)*u x) (hg : PolynomialGrowth u) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, ‖u x‖ ≤ A * Real.exp (-(edgeRate d p/128)*latticeDist x 0) := by
  have h := hE.2.trans_lt (edge_bounds hd hL).2.1
  have he := (odd_reduction ω ((solution_iff ω u E).mp hu) (edge_gap h)).2
  by_cases hx : ∃ i, u (oddEmbedding d i) ≠ 0
  · obtain ⟨i,hi⟩ := hx
    obtain ⟨C,hC,hdec⟩ := hev.generalized _ ((squaredEnergy_bijOn hd hL).mapsTo hE)
      (mt (algebraic_squaredEnergy_iff d E).mp ht) _ (restrict_equation h hu)
      (polynomial_odd hg i) i hi
    exact recover_decay ω he hC hm hdec
  push Not at hx
  have hz : u = 0 := solution_ext ω (edge_gap h) hu (by simp [hamiltonian,adjacency]) (by
    intro x
    obtain ⟨i,rfl⟩ := (cellEquiv d).surjective x
    exact hx i)
  exact ⟨1,one_pos,fun x => by rw [hz]; simp; positivity⟩

theorem EdgeEvent.finite_multiplicity (hev : EdgeEvent p L ω) (X : Calculus)
    (hd : 2 ≤ d) (hL : 1 ≤ L) (hE : E ∈ Icc 0 (edgeWidth d L))
    (ht : Transcendental ℚ E) :
    FiniteDimensional ℂ (eigenspace (H ω).toLinearMap (E:ℂ)) :=
  finite_lattice_eigenspace (hE.2.trans_lt (edge_bounds hd hL).2.1)
    (hev.finite (cellResolution X ω) _ ((squaredEnergy_bijOn hd hL).mapsTo hE)
      (mt (algebraic_squaredEnergy_iff d E).mp ht))

theorem EdgeEvent.compact_density (hev : EdgeEvent p L ω) (X : Calculus)
    (hd : 2 ≤ d) (hL : 1 ≤ L) (hE : E ∈ Icc 0 (edgeWidth d L))
    (ht : IsAlgebraic ℚ E) :
    (compactModes (H ω) E).topologicalClosure = eigenspace (H ω).toLinearMap (E:ℂ) :=
  lattice_compact_density ω (latticeResolution X ω) (hE.2.trans_lt (edge_bounds hd hL).2.1)
    (hev.compact _ ((squaredEnergy_bijOn hd hL).mapsTo hE)
      ((algebraic_squaredEnergy_iff d E).mpr ht) (cellResolution X ω))

end QuantumPercolation
