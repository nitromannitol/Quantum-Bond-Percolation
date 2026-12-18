import QuantumPercolation.GraphDecay
import QuantumPercolation.SpectralSupport
import QuantumPercolation.Probability.MultiplierEnvelope

/-! Borel multipliers, restricted evolution for all times, and the annealed estimate. -/
namespace QuantumPercolation
open LatticeProb Set MeasureTheory Filter
noncomputable section
variable {d L : ℕ} {p : unitInterval} {ω : Config d} {ι : Type}
  {T : Waves ι →L[ℂ] Waves ι} {I : Set ℝ} {γ r R : ℝ}

def restrictedPhase (I : Set ℝ) (s : ℝ) :=
  I.indicator (fun E => Complex.exp (-Complex.I * s * E))

theorem admissible_phase (hI : MeasurableSet I) (s : ℝ) : Admissible I (restrictedPhase I s) := by
  refine ⟨Measurable.indicator (by fun_prop) hI,fun t => ?_,fun _ ht => indicator_of_notMem ht _⟩
  by_cases ht : t ∈ I
  · simp [restrictedPhase,ht,Complex.norm_exp]
  simp [restrictedPhase,ht]

theorem Resolution.multiplier [DecidableEq ι] (S : Resolution T) (x y : ι)
    (hg : 0 < γ) (h : S.envelope I x y ≤ Real.exp (-γ * max (r-R) 0))
    {f : ℝ → ℂ} (hf : Admissible I f) :
    ‖S.apply f hf.bounded (delta y) x‖ ≤ Real.exp (γ*R) * Real.exp (-γ*r) := by
  rw [← Real.exp_add]
  exact (S.entry_le_envelope hf x y).trans (h.trans (Real.exp_le_exp.mpr
    (by nlinarith [le_max_left (r-R) 0])))

theorem EdgeEvent.multipliers (h : EdgeEvent p L ω) (hm : 0 < edgeRate d p) (X : Calculus)
    {f : ℝ → ℂ} (hf : Admissible (Icc 0 (edgeWidth d L)) f) :
    let γ := edgeRate d p / 128
    (∀ x y, ‖(latticeResolution X ω).apply f hf.bounded (delta y) x‖ ≤
      Real.exp (γ*edgeRadius p L ω x) * Real.exp (-γ*latticeDist x y)) ∧
    ∀ a, ∀ x y : cluster ω a, ‖(componentResolution ω a X).apply f hf.bounded (delta y) x‖ ≤
      Real.exp (γ*edgeRadius p L ω x) * Real.exp (-γ*latticeDist x.val y.val) := by
  have he (x y) := (latticeResolution X ω).multiplier x y (γ := edgeRate d p/128) (by positivity) (h.envelope X x y) hf
  refine ⟨he,fun a x y => ?_⟩
  rw [component_multiplier]
  exact he x y

theorem lattice_expectation (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (X : Calculus) :
    ∀ᶠ L : ℕ in atTop, ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ x y : Site d,
      Integrable (fun ω => (latticeResolution X ω).envelope (Icc 0 (edgeWidth d L)) x y)
        (bondLaw d p) ∧
      (∫ ω, (latticeResolution X ω).envelope (Icc 0 (edgeWidth d L)) x y ∂bondLaw d p) ≤
        K * Real.exp (-k * (latticeDist x y : ℝ)^stretch d) := by
  have hd' : 0 < d := by omega
  have hm := edgeRate_pos hd' hp hp'
  filter_upwards [eventually_edge_event hd hp hp'] with L h
  exact integral_lattice_envelope X X.support measurableSet_Icc hd' _ (by norm_num)
    (γ := edgeRate d p/128) (by positivity) h.1 (h.2.mono fun ω he => he.envelope X)

end
end QuantumPercolation
