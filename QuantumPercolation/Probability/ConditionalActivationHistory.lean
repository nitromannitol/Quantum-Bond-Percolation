import QuantumPercolation.Probability.ConditionalBoxTest
import QuantumPercolation.Probability.ConditionalInfiniteHistory

/-! Product conditioning on the actual freezing history, given the
independently sampled shape field. -/

open MeasureTheory ProbabilityTheory Set

namespace QuantumPercolation

variable {d : ℕ}

/-- Membership in the actual frozen set is measurable in the canonical
activation field. The finite record is the entire dependence neighborhood. -/
theorem measurable_activationFrozenStage_mem
    (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ) (shape : CellIndex d → Star d)
    (hpos : ∀ j, 1 ≤ scales j) (hscale : ∀ j, 2 * scales j ≤ scales (j + 1))
    (n : ℕ) (x : CellIndex d) :
    MeasurableSet {a | x ∈ activationFrozenStage scales rates z shape a n} := by
  classical
  let S := cellBall x (1000 * scales n)
  let extend (w : S → Bool) : CellIndex d → Bool :=
    fun i => if hi : i ∈ S then w ⟨i, hi⟩ else false
  let E : Set (S → Bool) := {w | x ∈ activationFrozenStage scales rates z shape (extend w) n}
  have hm : MeasurableSet E := (Set.toFinite _).measurableSet
  have he : {a | x ∈ activationFrozenStage scales rates z shape a n} = S.restrict ⁻¹' E := by
    ext a
    apply activationFrozenStage_mem_congr_near scales rates z hpos hscale shape shape
      a (extend (S.restrict a)) n x
    intro i hi
    have hiS : i ∈ S := (mem_cellBall (by
      have h := hpos n
      omega)).mpr hi
    simp [extend, hiS]
  rw [he]
  exact (Finset.measurable_restrict S) hm

/-- Conditional on the independently sampled shape field and the full
actual activation history, every still-free deterministic finite group
of activations retains its Bernoulli product law. The identity is with
every measurable history event, allowing even infinite frozen records. -/
theorem activationFrozenStage_measure_unseen (q : unitInterval)
    (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ) (shape : CellIndex d → Star d)
    (hpos : ∀ j, 1 ≤ scales j) (hscale : ∀ j, 2 * scales j ≤ scales (j + 1))
    (n : ℕ) (A : Finset (CellIndex d)) (E : Set (CellIndex d → Bool)) (hE : MeasurableSet E)
    (hrecord : ∀ w w', frozenRecord (activationFrozenStage scales rates z shape w' n) w' =
      frozenRecord (activationFrozenStage scales rates z shape w n) w → (w' ∈ E ↔ w ∈ E))
    (B : Set (A → Bool)) (hB : MeasurableSet B) :
    (Measure.infinitePi (fun _ : CellIndex d => bernoulliMeasure true false q))
      {w | w ∈ E ∧ (∀ i ∈ A, i ∉ activationFrozenStage scales rates z shape w n) ∧ A.restrict w ∈ B} =
    (Measure.infinitePi (fun _ : CellIndex d => bernoulliMeasure true false q))
      {w | w ∈ E ∧ ∀ i ∈ A, i ∉ activationFrozenStage scales rates z shape w n} *
      Measure.pi (fun _ : A => bernoulliMeasure true false q) B := by
  have hmeas := measurable_activationFrozenStage_mem scales rates z shape hpos hscale n
  unfold activationFrozenStage at hmeas hrecord ⊢
  apply measure_frozenStage_unseen _ _ _ _ _ _ _
  · intro j F a a' hagree Q
    apply failedActivationTest_congr
    intro i _
    refine ⟨rfl, ?_⟩
    classical
    by_cases hi : i ∈ F
    · simp [frozenRecord, hi, hagree i hi]
    · simp [frozenRecord, hi]
  · exact hmeas
  · exact hE
  · exact hrecord
  · exact hB

end QuantumPercolation
