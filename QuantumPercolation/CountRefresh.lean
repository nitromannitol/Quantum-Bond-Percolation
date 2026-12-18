import QuantumPercolation.StableHistory
import QuantumPercolation.Probability.ConditionalFiniteMeasure

/-! Finite Bernoulli calculation for the adaptive redraw, indexed by the actual odd columns. -/

namespace QuantumPercolation
open MeasureTheory ProbabilityTheory Finite LatticeProb
open scoped ENNReal
noncomputable section
variable {d : ℕ}

def columnCell (C : Finset (CellIndex d)) (i : oddCellSet C) : CellIndex d :=
  (cellEquiv d).symm i.val

theorem columnCell_injective (C : Finset (CellIndex d)) : Function.Injective (columnCell C) :=
  fun _ _ h => Subtype.ext ((cellEquiv d).symm.injective h)

def redrawSample (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ)
    (C : Finset (CellIndex d)) (w : CellSample d) (v : oddCellSet C → Bool) :=
  refreshBits (redrawCells L m z n C w) w (Function.extend (columnCell C) v (fun _ => false))

theorem redrawSample_restrict (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ)
    (C : Finset (CellIndex d)) (w : CellSample d) (v : CellIndex d → Bool) :
    redrawSample L m z n C w (v ∘ columnCell C) = refreshBits (redrawCells L m z n C w) w v := by
  classical
  funext i
  by_cases hi : i ∈ redrawCells L m z n C w
  · have hx : columnCell C (oddCellEquiv C ⟨i,(mem_exceptionalSites.mp hi).1⟩) = i :=
      (cellEquiv d).symm_apply_apply i
    unfold redrawSample
    rw [← hx]
    simp only [refreshBits,(columnCell_injective C).extend_apply,Function.comp_apply]
    simp [hx,hi]
  simp [redrawSample,refreshBits,hi]

theorem countFailure_finite (p : unitInterval) (hd : 0 < d) (hp : 0 < (p:ℝ))
    (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n s : ℕ) (c : Site d) (t : ℝ)
    (hpos : ∀ i, 1 ≤ L i) (hscale : ∀ i, 2*L i ≤ L (i+1)) {ε : ℝ}
    (hb : ∀ w : CellSample d,
      let q := starActivation d p
      let C := cellBox c s
      (FiniteLaw.product (fun _ : oddCellSet C => FiniteLaw.bernoulli q q.2.1 q.2.2)).prob
        (fun v => redrawSample L m z n C w v ∈ countFailure L m z n s c t) ≤ ε) :
    (cellActivationLaw d p).real (countFailure L m z n s c t) ≤ ε := by
  letI := starShapeLaw_isProbabilityMeasure hd hp
  letI : IsProbabilityMeasure (cellActivationLaw d p) := by unfold cellActivationLaw; infer_instance
  let C := cellBox c s
  let q := starActivation d p
  let μ := bernoulliMeasure true false q
  let E := countFailure L m z n s c t
  have hε : 0 ≤ ε := (FiniteLaw.prob_nonneg _ _).trans (hb (fun _ => (false,fun _ => true)))
  rw [measureReal_def,← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε]
  refine prob_refreshBits_le μ (starShapeLaw d p) (redrawCells L m z n C)
    (measurable_redrawCells L m z n hpos hscale C) (redrawCells_stable L m z n C) E
    (measurable_countFailure L m z n hpos hscale s c t) ?_
  intro w
  let T : Set (oddCellSet C → Bool) := {v | redrawSample L m z n C w v ∈ E}
  have he : {v | refreshBits (redrawCells L m z n C w) w v ∈ E} =
      (fun v => v ∘ columnCell C) ⁻¹' T := by
    ext v
    simp only [Set.mem_setOf_eq,Set.mem_preimage,T,redrawSample_restrict]
  rw [he,← Measure.map_apply (by fun_prop) (Set.toFinite T).measurableSet,
    show (Measure.infinitePi (fun _ : CellIndex d => μ)).map (fun v => v ∘ columnCell C) = Measure.infinitePi (fun _ : oddCellSet C => μ) from infinitePi_map_injective (μ := fun _ => μ) _ (columnCell_injective C),
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε]
  unfold T
  rw [← measureReal_def,← FiniteLaw.ofMeasure_prob _ (fun v => redrawSample L m z n C w v ∈ E),
    FiniteLaw.ofMeasure_infinitePi]
  simp only [μ,FiniteLaw.ofMeasure_bernoulli]
  exact hb w

end
end QuantumPercolation
