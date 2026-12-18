import QuantumPercolation.Probability.BernoulliBond
import Mathlib.Probability.ConditionalProbability

/-! Nonempty shapes and independent Bernoulli activations of odd stars. -/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace QuantumPercolation

/-- The all-closed star. -/
def closedStar (d : ℕ) : Star d := fun _ => false

theorem starLaw_closed (d : ℕ) (p : unitInterval) :
    starLaw d p {closedStar d} = (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (2 * d) := by
  rw [starLaw, Measure.infinitePi_singleton_of_fintype]
  simp [closedStar, bernoulliMeasure_def, Fintype.card_prod, mul_comm]

/-- The opening rate, equal to the probability that a star is nonempty. -/
noncomputable def starActivation (d : ℕ) (p : unitInterval) : unitInterval :=
  ⟨(starLaw d p).real ({closedStar d}ᶜ), measureReal_nonneg, measureReal_le_one⟩

theorem starActivation_val (d : ℕ) (p : unitInterval) :
    (starActivation d p : ℝ) = 1 - (1 - (p : ℝ)) ^ (2 * d) := by
  change (starLaw d p).real ({closedStar d}ᶜ) = _
  rw [measureReal_compl (measurableSet_singleton _), probReal_univ, measureReal_def,
    starLaw_closed, ENNReal.toReal_pow]
  simp

theorem starActivation_pos {d : ℕ} (hd : 0 < d) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    0 < (starActivation d p : ℝ) := by
  rw [starActivation_val]
  exact sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr p.2.2) (by linarith) (by omega))

/-- Shape sampled from the star law conditional on being nonempty. -/
noncomputable def starShapeLaw (d : ℕ) (p : unitInterval) : Measure (Star d) :=
  cond (starLaw d p) ({closedStar d}ᶜ)

theorem starShapeLaw_isProbabilityMeasure {d : ℕ} (hd : 0 < d) {p : unitInterval}
    (hp : 0 < (p : ℝ)) : IsProbabilityMeasure (starShapeLaw d p) := by
  apply cond_isProbabilityMeasure
  intro h
  have hpos := starActivation_pos hd hp
  change 0 < (starLaw d p).real ({closedStar d}ᶜ) at hpos
  simp only [measureReal_def, h, ENNReal.toReal_zero, lt_irrefl] at hpos

theorem ae_starShapeLaw_nonempty (d : ℕ) (p : unitInterval) :
    ∀ᵐ shape ∂starShapeLaw d p, shape ≠ closedStar d :=
  ae_cond_mem (measurableSet_singleton _).compl

/-- Activate a sampled shape, closing every bond when the bit is false. -/
def activateStar {d : ℕ} (a : Bool × Star d) : Star d :=
  if a.1 then a.2 else closedStar d

theorem measurable_activateStar (d : ℕ) : Measurable (@activateStar d) := by
  unfold activateStar
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_snd measurable_const

private theorem starLaw_eq_shape_add_closed (d : ℕ) (p : unitInterval) :
    (starLaw d p) ({closedStar d}ᶜ) • starShapeLaw d p +
      (starLaw d p) {closedStar d} • Measure.dirac (closedStar d) = starLaw d p := by
  ext t ht
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm _ (starShapeLaw d p t), starShapeLaw,
    cond_mul_eq_inter (measurableSet_singleton _).compl]
  have hclosed :
      (starLaw d p) {closedStar d} * (Measure.dirac (closedStar d)) t =
        (starLaw d p) ({closedStar d} ∩ t) := by
    rw [Measure.dirac_apply' _ ht]
    by_cases h : closedStar d ∈ t
    · have hs : ({closedStar d} : Set (Star d)) ∩ t = {closedStar d} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)
      simp [Set.indicator_of_mem h, hs]
    · have hs : ({closedStar d} : Set (Star d)) ∩ t = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr h)
      simp [Set.indicator_of_notMem h, hs]
  rw [hclosed, Set.inter_comm _ t, Set.inter_comm {closedStar d} t, add_comm]
  exact measure_inter_add_sdiff t (measurableSet_singleton _)

/-- The independent activation and nonempty shape reconstruct a single star. -/
theorem starShape_activate_law {d : ℕ} (hd : 0 < d) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ((bernoulliMeasure true false (starActivation d p)).prod (starShapeLaw d p)).map
      activateStar = starLaw d p := by
  letI := starShapeLaw_isProbabilityMeasure hd hp
  have hq : (↑(unitInterval.toNNReal (starActivation d p)) : ℝ≥0∞) =
      starLaw d p ({closedStar d}ᶜ) := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hq' : (↑(unitInterval.toNNReal (σ (starActivation d p))) : ℝ≥0∞) =
      starLaw d p {closedStar d} := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    change ENNReal.ofReal (1 - (starLaw d p).real ({closedStar d}ᶜ)) = _
    rw [measureReal_compl (measurableSet_singleton _), probReal_univ, sub_sub_cancel,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [bernoulliMeasure_def, Measure.add_prod, Measure.prod_smul_left,
    Measure.prod_smul_left, Measure.map_add _ _ (measurable_activateStar d),
    Measure.map_smul, Measure.map_smul, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map (measurable_activateStar d) measurable_prodMk_left,
    Measure.map_map (measurable_activateStar d) measurable_prodMk_left]
  change unitInterval.toNNReal (starActivation d p) • (starShapeLaw d p).map id +
    unitInterval.toNNReal (σ (starActivation d p)) •
      (starShapeLaw d p).map (fun _ => closedStar d) = _
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul]
  change (↑(unitInterval.toNNReal (starActivation d p)) : ℝ≥0∞) • starShapeLaw d p +
    (↑(unitInterval.toNNReal (σ (starActivation d p))) : ℝ≥0∞) •
      Measure.dirac (closedStar d) = _
  rw [hq, hq']
  exact starLaw_eq_shape_add_closed d p

/-- Independent activation and shape pairs at each odd site give precisely
the independent star law of the original bond configuration. -/
theorem starShape_activate_product_law {d : ℕ} (hd : 0 < d) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    (Measure.infinitePi (fun _ : OddSite d =>
      (bernoulliMeasure true false (starActivation d p)).prod (starShapeLaw d p))).map
      (fun pairs x => activateStar (pairs x)) = (bondLaw d p).map bondStars := by
  letI := starShapeLaw_isProbabilityMeasure hd hp
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_activateStar d), bondLaw_map_bondStars]
  simp only [starShape_activate_law hd hp]

end QuantumPercolation
