import QuantumPercolation.Probability.BernoulliStar
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The independent distinct-star factor in the walk estimate of Section 4.1. -/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace QuantumPercolation

theorem starShapeLaw_open_real {d : ℕ} (p : unitInterval) (i : StarDirection d) :
    (starShapeLaw d p).real {s | s i = true} = (p : ℝ) / (starActivation d p : ℝ) := by
  let openHere : Set (Star d) := {s | s i = true}
  have hmeas : MeasurableSet openHere := measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hsub : openHere ⊆ {closedStar d}ᶜ := by
    rintro s hs (rfl : s = closedStar d)
    change false = true at hs
    contradiction
  have hmass : starLaw d p openHere = (↑(unitInterval.toNNReal p) : ℝ≥0∞) := by
    have heval := Measure.infinitePi_map_eval (fun _ : StarDirection d =>
      bernoulliMeasure true false p) i
    have he := congrArg (fun m : Measure Bool => m {true}) heval
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)] at he
    rw [show (fun s : Star d => s i) ⁻¹' {true} = openHere from rfl] at he
    simpa [bernoulliMeasure_def, starLaw] using he
  change (starShapeLaw d p).real openHere = _
  rw [measureReal_def, starShapeLaw, cond_apply (measurableSet_singleton _).compl,
    Set.inter_eq_right.mpr hsub, hmass, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [starActivation, measureReal_def, div_eq_mul_inv, mul_comm]

theorem starShape_ratio_lt_one {d : ℕ} (hd : 0 < d) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    (p : ℝ) / (starActivation d p : ℝ) < 1 := by
  rw [div_lt_one (starActivation_pos hd hp₀), starActivation_val]
  have h := pow_lt_self_of_lt_one₀ (sub_pos.mpr hp₁) (by linarith : 1 - (p : ℝ) < 1)
    (by omega : 1 < 2 * d)
  linarith

/-- Requiring one specified bond at every listed odd site yields exactly
one factor p/q per site, even if a walk requires more bonds at that site. -/
theorem starShape_product_open_real {d : ℕ} (hd : 0 < d) {p : unitInterval} (hp : 0 < (p : ℝ))
    (sites : Finset (OddSite d)) (direction : OddSite d → StarDirection d) :
    (Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p)).real
      {b | ∀ x ∈ sites, b x (direction x) = true} =
        ((p : ℝ) / (starActivation d p : ℝ)) ^ sites.card := by
  letI := starShapeLaw_isProbabilityMeasure hd hp
  let events := fun x : OddSite d => ({b | b (direction x) = true} : Set (Star d))
  have heq : {b | ∀ x ∈ sites, b x (direction x) = true} =
      (sites : Set (OddSite d)).pi events := by
    ext b
    rfl
  rw [heq, measureReal_def, Measure.infinitePi_pi _]
  · simp only [ENNReal.toReal_prod]
    change (∏ x ∈ sites, (starShapeLaw d p).real (events x)) = _
    simp only [events, starShapeLaw_open_real, Finset.prod_const]
  · intro x _
    exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const

/-- Loop erasure gives a distance bound by the number of distinct sites
of the original walk, for any natural distance with a triangle inequality
and range-one edges. -/
theorem walk_dist_le_card_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (δ : V → V → ℕ) (hdiag : ∀ x, δ x x = 0)
    (htriangle : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hstep : ∀ {x y}, G.Adj x y → δ x y ≤ 1)
    {x y : V} (walk : G.Walk x y) : δ x y ≤ walk.support.toFinset.card := by
  have hlength {x y : V} (w : G.Walk x y) : δ x y ≤ w.length := by
    induction w with
    | nil => simp [hdiag]
    | @cons a b c hab _w ih =>
      exact (htriangle a b c).trans (by simpa [add_comm] using Nat.add_le_add (hstep hab) ih)
  have hsubset : walk.bypass.support.toFinset ⊆ walk.support.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (walk.support_bypass_subset_support (List.mem_toFinset.mp hv))
  have hc := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup walk.bypass_isPath.support_nodup,
    SimpleGraph.Walk.length_support] at hc
  exact (hlength walk.bypass).trans (Nat.le_trans (Nat.le_succ _) hc)

/-- If a walk event requires at least one chosen entry at every distinct
odd site visited, its probability is bounded by the distance exponent. -/
theorem starShape_walk_event_le {d : ℕ} (hd : 0 < d) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (sites : Finset (OddSite d)) (direction : OddSite d → StarDirection d) (r : ℕ)
    (hr : r ≤ sites.card) (event : Set (OddSite d → Star d))
    (hrequired : event ⊆ {b | ∀ x ∈ sites, b x (direction x) = true}) :
    (Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p)).real event ≤
      ((p : ℝ) / (starActivation d p : ℝ)) ^ r := by
  letI := starShapeLaw_isProbabilityMeasure hd hp₀
  refine (measureReal_mono hrequired).trans ?_
  rw [starShape_product_open_real hd hp₀]
  exact pow_le_pow_of_le_one (div_nonneg hp₀.le (starActivation_pos hd hp₀).le)
    (starShape_ratio_lt_one hd hp₀ hp₁).le hr

end QuantumPercolation
