import QuantumPercolation.Probability.ConditionalBlocks
import QuantumPercolation.Probability.ConditionalFreezeHistory

/-! Product-law preservation for a freezing history on the entire
coordinate space. The history itself may have probability zero. -/

open MeasureTheory ProbabilityTheory Set

namespace QuantumPercolation

variable {ι : Type*}

/-- The restrictions to a set and its complement are independent
under a product law. Unlike a finite-pair lemma, either part may be infinite. -/
theorem indepFun_infinitePi_compl {γ : Type*} [MeasurableSpace γ]
    (μ : ι → Measure γ) [∀ i, IsProbabilityMeasure (μ i)] (A : Set ι) :
    IndepFun ((Aᶜ : Set ι).restrict : (ι → γ) → (↥(Aᶜ : Set ι) → γ)) (A.restrict : (ι → γ) → (A → γ))
      (Measure.infinitePi μ) := by
  let κ : Bool → Type _ := fun flag => if flag then ↥A else ↥(Aᶜ : Set ι)
  let index : ∀ b : Bool, κ b → ι := fun b => by cases b <;> exact Subtype.val
  have hinj : Function.Injective (fun t : (b : Bool) × κ b => index t.1 t.2) := by
    rintro ⟨b, i⟩ ⟨c, j⟩ h
    cases b <;> cases c
    · exact congrArg (Sigma.mk false) (Subtype.ext (show i.val = j.val from h))
    · exact False.elim (i.property (show i.val ∈ A from (show i.val = j.val from h).symm ▸ j.property))
    · exact False.elim (j.property (show j.val ∈ A from (show i.val = j.val from h) ▸ i.property))
    · exact congrArg (Sigma.mk true) (Subtype.ext (show i.val = j.val from h))
  exact (iIndepFun_infinitePi_blocks (μ := μ) index hinj).indepFun
    (show false ≠ true by decide)

/-- Complete an observation on the complement with a fixed value on
the omitted coordinates. -/
noncomputable def fillComplement (A : Set ι) (w : ↥(Aᶜ : Set ι) → Bool) : ι → Bool := by
  classical
  exact fun i => if hi : i ∈ Aᶜ then w ⟨i, hi⟩ else false

theorem measurable_fillComplement (A : Set ι) : Measurable (fillComplement A) := by
  classical
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ Aᶜ
  · simpa only [fillComplement, dif_pos hi] using
      (measurable_pi_apply (⟨i, hi⟩ : ↥(Aᶜ : Set ι)) :
        Measurable (fun w : ↥(Aᶜ : Set ι) → Bool => w ⟨i, hi⟩))
  · simpa only [fillComplement, dif_neg hi] using (measurable_const : Measurable (fun _ : ↥(Aᶜ : Set ι) → Bool => false))

/-- At a fixed stage, any measurable event determined by the frozen
record factors from the bits at a specified finite set of still-free
sites. Crucially, the proof does not condition on a singleton value
of the entire (possibly infinite) freezing record. -/
theorem measure_frozenStage_unseen {Box : Type*}
    (μ : ι → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (dist : ι → ι → ℕ) (box : ℕ → Box → Set ι)
    (failed : ℕ → Set ι → (ι → Bool) → Box → Prop)
    (scale radius cap : ℕ → ℕ)
    (hdepends : ∀ n F (sample sample' : ι → Bool), (∀ x ∈ F, sample' x = sample x) →
      ∀ Q, failed n F sample' Q ↔ failed n F sample Q)
    (n : ℕ)
    (hFmeas : ∀ i, MeasurableSet {w | i ∈ frozenStage dist box failed scale radius cap w n})
    (A : Finset ι) (E : Set (ι → Bool)) (hE : MeasurableSet E)
    (hrecord : ∀ w w', frozenRecord (frozenStage dist box failed scale radius cap w' n) w' =
        frozenRecord (frozenStage dist box failed scale radius cap w n) w →
      (w' ∈ E ↔ w ∈ E))
    (B : Set (A → Bool)) (hB : MeasurableSet B) :
    (Measure.infinitePi μ)
      {w | w ∈ E ∧ (∀ i ∈ A, i ∉ frozenStage dist box failed scale radius cap w n) ∧ A.restrict w ∈ B} =
    (Measure.infinitePi μ)
      {w | w ∈ E ∧ ∀ i ∈ A, i ∉ frozenStage dist box failed scale radius cap w n} *
      Measure.pi (fun i : A => μ i) B := by
  classical
  let P := Measure.infinitePi μ
  let F := fun w => frozenStage dist box failed scale radius cap w n
  let history := {w | w ∈ E ∧ ∀ i ∈ A, i ∉ F w}
  let completed := fun w : ↥((A : Set ι)ᶜ) → Bool => fillComplement (A : Set ι) w
  have hm : MeasurableSet history := by
    have hm' : MeasurableSet (⋂ i ∈ A, {w | i ∈ F w}ᶜ) :=
      MeasurableSet.biInter A.countable_toSet (fun i _ => (hFmeas i).compl)
    have he : history = E ∩ ⋂ i ∈ A, {w | i ∈ F w}ᶜ := by ext w; simp [history]
    rw [he]
    exact hE.inter hm'
  have hstable (w w' : ι → Bool) (hagree : ∀ i ∉ A, w' i = w i) (hw : w ∈ history) :
      w' ∈ history := by
    have he : ∀ x ∈ F w, w' x = w x := fun x hx =>
      hagree x (fun h => hw.2 x h hx)
    have hr := (frozenStage_record_eq_iff dist box failed scale radius cap hdepends w w' n).mpr he
    have hf := frozenStage_eq_of_agree dist box failed scale radius cap hdepends w w' n he
    refine ⟨(hrecord w w' hr).mpr hw.1, fun i hi hmem => hw.2 i hi ?_⟩
    change i ∈ frozenStage dist box failed scale radius cap w n
    rw [← hf]
    exact hmem
  have hhistory : history = ((A : Set ι)ᶜ).restrict ⁻¹' (completed ⁻¹' history) := by
    ext w
    have hsame (i : ι) (hi : i ∉ A) : completed (((A : Set ι)ᶜ).restrict w) i = w i := by
      simp [completed, fillComplement, show i ∈ (A : Set ι)ᶜ from hi]
    constructor
    · exact hstable w _ hsame
    · exact hstable _ w (fun i hi => (hsame i hi).symm)
  have hcomp : MeasurableSet (completed ⁻¹' history) := (measurable_fillComplement _ ) hm
  have hind := indepFun_infinitePi_compl μ (A : Set ι)
  have hfactor := hind.measure_inter_preimage_eq_mul _ _ hcomp hB
  have he : {w | w ∈ E ∧ (∀ i ∈ A, i ∉ F w) ∧ A.restrict w ∈ B} =
      history ∩ A.restrict ⁻¹' B := by ext w; simp only [history, mem_setOf_eq, mem_inter_iff, mem_preimage]; tauto
  change P {w | w ∈ E ∧ (∀ i ∈ A, i ∉ F w) ∧ A.restrict w ∈ B} = P history * _
  rw [he]
  rw [hhistory]
  change (Measure.infinitePi μ) (((A : Set ι)ᶜ).restrict ⁻¹' (completed ⁻¹' history) ∩
    (A : Set ι).restrict ⁻¹' B) =
      (Measure.infinitePi μ) (((A : Set ι)ᶜ).restrict ⁻¹' (completed ⁻¹' history)) * _
  rw [hfactor]
  congr 1
  change (Measure.infinitePi μ) (A.restrict ⁻¹' B) = _
  rw [← Measure.map_apply (Finset.measurable_restrict A) hB, Measure.infinitePi_map_restrict]

end QuantumPercolation
