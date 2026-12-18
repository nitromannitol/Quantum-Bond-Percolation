import QuantumPercolation.Probability.ConditionalStopping
import QuantumPercolation.Probability.ConditionalFiniteMeasure

/-! The fresh independent coins offered at each continued layer of Section 5.2. -/

open MeasureTheory ProbabilityTheory

namespace QuantumPercolation.FiniteLaw

theorem prob_product_bernoulli_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : unitInterval) (i : ι) :
    (product (fun _ : ι => bernoulli θ θ.2.1 θ.2.2)).prob (fun w => w i = true) = θ := by
  let μ := fun _ : ι => bernoulliMeasure true false θ
  have hmass : ofMeasure (Measure.infinitePi μ) =
      product (fun _ : ι => bernoulli θ θ.2.1 θ.2.2) := by
    rw [ofMeasure_infinitePi]
    simp only [μ, ofMeasure_bernoulli]
  rw [← hmass, ofMeasure_prob]
  have he := congrArg (fun m : Measure Bool => m.real {true})
    (Measure.infinitePi_map_eval μ i)
  rw [measureReal_def, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)] at he
  exact he.trans (by simp [μ, measureReal_def, bernoulliMeasure_def])

/-- If a continued layer contains a qualifying site among the offered
sites, the conditional probability of selecting none is at most
`1 - θ` under the fresh coin law. -/
theorem prob_mark_layer_failure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : unitInterval) (offered : Finset ι) (good : Set ι)
    (hwitness : ∃ i ∈ offered, i ∈ good) :
    (product (fun _ : ι => bernoulli θ θ.2.1 θ.2.2)).prob
      (fun coins => ∀ i ∈ offered, i ∈ good → coins i = false) ≤ 1 - θ := by
  obtain ⟨i, hi, hgood⟩ := hwitness
  let P := product (fun _ : ι => bernoulli θ θ.2.1 θ.2.2)
  calc
    _ ≤ P.prob (fun coins => ¬ coins i = true) := by
      apply P.prob_mono
      intro coins h
      rw [h i hi hgood]
      exact Bool.false_ne_true
    _ = _ := by rw [prob_not, prob_product_bernoulli_eval θ i]

end QuantumPercolation.FiniteLaw
