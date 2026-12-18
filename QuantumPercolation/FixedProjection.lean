import QuantumPercolation.EdgeEvent

/-! Step 3 of Section 3.3 at a fixed real energy. The exceptional set may depend on that energy. -/
namespace QuantumPercolation
open Filter MeasureTheory Set LatticeProb Function
variable {d : ℕ} {p : unitInterval}

theorem fixed_projection_approximation (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ squaredWindow d N,
      ∀ᵐ ω ∂bondLaw d p, ∀ x : CellIndex d, ∀ᶠ s : ℕ in atTop,
        ∃ hs : 0 < s,
          let u := extendedLevel ω (centerBox x s) ⟨x,center_mem x hs⟩ z
          (support ⇑u).Finite ∧ cellOperator ω u = (z:ℂ) • u ∧
          ∀ S : Resolution (cellOperator ω),
            ‖S.proj {z} (measurableSet_singleton z) (delta x) - u‖ ≤
              Real.exp (-(edgeRate d p/8)*s) := by
  classical
  have hd' : 0 < d := by omega
  have hm := edgeRate_pos hd' hp hp'
  filter_upwards [fixed_energy hd hp hp'] with N hf
  intro z hz
  let a := gammaTop d - ((N:ℝ)^5)⁻¹
  let b := gammaTop d
  have he := fixed_eventual_exclusion (P := bondLaw d p) (a := a) (b := b) (m := edgeRate d p)
    hd' z (fun x => (eventually_ge_atTop N).mono fun s hs => hf s hs x z hz)
  filter_upwards [he] with ω hω
  intro x
  filter_upwards [hω x,eventually_ge_atTop 2,surface_eventually d hm] with s hx hs hr
  have hs' : 0 < s := by omega
  rw [badBox,dif_pos hs'] at hx
  let y : centerBox x s := ⟨x,center_mem x hs'⟩
  have hh (S : Resolution (cellOperator ω)) := singleton_approximation ω (centerBox x s) y S
    (Real.exp_pos _).le (a := a) (b := b) (z := z) ⟨hz,hx⟩
  refine ⟨hs',?_,?_,fun S => ?_⟩
  · exact (centerBox x s).finite_toSet.subset fun i hi =>
      by_contra fun hn => hi (boxExtension_zero _ _ hn)
  · by_cases hmem : z ∈ levels (boxMatrix_symmetric ω (centerBox x s))
    · apply removable_eigen
      apply Finset.mem_filter.mpr
      refine ⟨hmem,fun hv => hx ⟨hz,?_⟩⟩
      exact (strict_at_visible_pole _ _ (Finset.mem_filter.mpr ⟨hmem,hv⟩) hv _).le
    rw [extendedLevel_eq_zero _ _ _ hmem,map_zero,smul_zero]
  · exact (((hh S).2.2).trans (centered_surface hd' x hs _)).trans
      ((le_add_of_nonneg_right (surface_nonneg _ _ _)).trans hr)

end QuantumPercolation
