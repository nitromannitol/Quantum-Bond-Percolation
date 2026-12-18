import QuantumPercolation.Probability.ConditionalExposure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.ProductMeasure

/-! Relate finite probability calculations to the canonical product measure. -/

open MeasureTheory ProbabilityTheory

namespace QuantumPercolation.FiniteLaw

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The point-mass law of a probability measure on a finite sample space. -/
noncomputable def ofMeasure (μ : Measure α) [IsProbabilityMeasure μ] : FiniteLaw α where
  mass a := μ.real {a}
  mass_nonneg _ := measureReal_nonneg
  sum_mass := by simp

theorem ofMeasure_prob (μ : Measure α) [IsProbabilityMeasure μ] (event : α → Prop) :
    (ofMeasure μ).prob event = μ.real {a | event a} := by
  classical
  let s := Finset.univ.filter event
  rw [show {a | event a} = (s : Set α) from by ext a; simp [s],
    ← sum_measureReal_singleton s]
  simp only [prob, expect, ofMeasure, s, Finset.sum_filter, mul_ite, mul_one, mul_zero]

/-- The real point masses of a finite product agree with the finite law
used for strip and adaptive query arguments. -/
theorem ofMeasure_infinitePi {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (μ : ι → Measure γ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ofMeasure (Measure.infinitePi μ) = product (fun i => ofMeasure (μ i)) := by
  apply FiniteLaw.ext
  intro w
  change (Measure.infinitePi μ).real {w} = ∏ i, (μ i).real {w i}
  rw [measureReal_def, Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]
  rfl

theorem ofMeasure_bernoulli (q : unitInterval) :
    ofMeasure (bernoulliMeasure true false q) = bernoulli q q.2.1 q.2.2 := by
  apply FiniteLaw.ext
  intro b
  cases b <;> simp [ofMeasure, measureReal_def, bernoulliMeasure_def, bernoulli]

/-- A finite adaptive history factors from any event on the unobserved
coordinates, formulated for the canonical product measure. -/
theorem measureReal_adaptiveTrace_unseen {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq ι] [DecidableEq κ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : ι → Measure γ) (ν : κ → Measure γ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (ν j)]
    (query : List ((ι ⊕ κ) × γ) → Option (ι ⊕ κ)) (n : ℕ) (reference : ι ⊕ κ → γ)
    (hseen : ∀ record ∈ adaptiveTrace query n reference, ∃ i, record.1 = Sum.inl i)
    (event : Set (κ → γ)) :
    (Measure.infinitePi (Sum.elim μ ν)).real
        {w | adaptiveTrace query n w = adaptiveTrace query n reference ∧ w ∘ Sum.inr ∈ event} =
      (Measure.infinitePi (Sum.elim μ ν)).real
        {w | adaptiveTrace query n w = adaptiveTrace query n reference} *
          (Measure.infinitePi ν).real event := by
  letI (i : ι ⊕ κ) : IsProbabilityMeasure (Sum.elim μ ν i) := by
    cases i with
    | inl i => exact inferInstanceAs (IsProbabilityMeasure (μ i))
    | inr i => exact inferInstanceAs (IsProbabilityMeasure (ν i))
  have he : (ofMeasure (Measure.infinitePi ν)).prob (· ∈ event) =
      (Measure.infinitePi ν).real event := ofMeasure_prob (Measure.infinitePi ν) (· ∈ event)
  rw [← ofMeasure_prob, ← ofMeasure_prob, ← he,
    ofMeasure_infinitePi, ofMeasure_infinitePi]
  have hsplit : (fun i => ofMeasure (Sum.elim μ ν i)) =
      Sum.elim (fun i => ofMeasure (μ i)) (fun i => ofMeasure (ν i)) := by
    funext i
    cases i <;> rfl
  rw [hsplit]
  exact adaptiveTrace_unseen_product (fun i => ofMeasure (μ i)) (fun i => ofMeasure (ν i))
    query n reference hseen (· ∈ event)

/-- At every positive-mass adaptive history the conditional law of the
unseen values is exactly their original product law. -/
theorem cond_map_adaptiveTrace_unseen {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq ι] [DecidableEq κ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : ι → Measure γ) (ν : κ → Measure γ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (ν j)]
    (query : List ((ι ⊕ κ) × γ) → Option (ι ⊕ κ)) (n : ℕ) (reference : ι ⊕ κ → γ)
    (hseen : ∀ record ∈ adaptiveTrace query n reference, ∃ i, record.1 = Sum.inl i)
    (hpos : Measure.infinitePi (Sum.elim μ ν)
      {w | adaptiveTrace query n w = adaptiveTrace query n reference} ≠ 0) :
    (cond (Measure.infinitePi (Sum.elim μ ν))
      {w | adaptiveTrace query n w = adaptiveTrace query n reference}).map
        (fun w => w ∘ Sum.inr) = Measure.infinitePi ν := by
  letI (i : ι ⊕ κ) : IsProbabilityMeasure (Sum.elim μ ν i) := by
    cases i with
    | inl i => exact inferInstanceAs (IsProbabilityMeasure (μ i))
    | inr i => exact inferInstanceAs (IsProbabilityMeasure (ν i))
  let P := Measure.infinitePi (Sum.elim μ ν)
  let past := {w | adaptiveTrace query n w = adaptiveTrace query n reference}
  have hmeas : MeasurableSet past := (Set.toFinite _).measurableSet
  letI : IsProbabilityMeasure (cond P past) := cond_isProbabilityMeasure hpos
  ext event he
  have hf : Measurable (fun w : ι ⊕ κ → γ => w ∘ Sum.inr) := by
    exact measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rw [Measure.map_apply hf he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (cond P past) _) (measure_ne_top _ _)).1
  rw [cond_apply hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (P.real past)⁻¹ * P.real {w | w ∈ past ∧ w ∘ Sum.inr ∈ event} = _
  have hfact : P.real {w | w ∈ past ∧ w ∘ Sum.inr ∈ event} =
      P.real past * (Measure.infinitePi ν).real event :=
    measureReal_adaptiveTrace_unseen μ ν query n reference hseen event
  rw [hfact]
  have hne : P.real past ≠ 0 := (ENNReal.toReal_pos hpos (measure_ne_top _ _)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rfl

end QuantumPercolation.FiniteLaw
