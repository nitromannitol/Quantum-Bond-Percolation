import QuantumPercolation.Probability.BernoulliBond
import QuantumPercolation.Probability.ConditionalInfiniteHistory

/-! Stationarity and finite energy for the original independent bond
product law. -/

open MeasureTheory ProbabilityTheory LatticeProb Set

namespace QuantumPercolation

variable {d : ℕ}

def bondTranslate (a : Site d) : Bond d ≃ Bond d where
  toFun e := (a + e.1, e.2)
  invFun e := (-a + e.1, e.2)
  left_inv e := by simp
  right_inv e := by simp

def translateConfig (a : Site d) (ω : Config d) : Config d :=
  fun e => ω (bondTranslate a e)

theorem measurable_translateConfig (a : Site d) : Measurable (translateConfig a) := by
  unfold translateConfig
  fun_prop

theorem bondLaw_map_translate (p : unitInterval) (a : Site d) :
    (bondLaw d p).map (translateConfig a) = bondLaw d p :=
  infinitePi_map_injective (bondTranslate a) (bondTranslate a).injective

theorem translateConfig_add (a b : Site d) (ω : Config d) :
    translateConfig (a+b) ω = translateConfig a (translateConfig b ω) := by
  funext e
  simp [translateConfig, bondTranslate, add_comm, add_left_comm]

def bondPattern (A : Finset (Bond d)) (assignment : A → Bool) : Set (Config d) :=
  {ω | A.restrict ω = assignment}

theorem measurableSet_bondPattern (A : Finset (Bond d)) (assignment : A → Bool) :
    MeasurableSet (bondPattern A assignment) := by
  change MeasurableSet ((A.restrict : Config d → (A → Bool)) ⁻¹' {assignment})
  exact (Finset.measurable_restrict A) (measurableSet_singleton assignment)

theorem bernoulli_true_false_singleton_pos (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (b : Bool) :
    0 < (bernoulliMeasure true false p) {b} := by
  cases b
  · simp [bernoulliMeasure_def]
    have h : 0 < ((unitInterval.symm p : unitInterval) : ℝ) := sub_pos.mpr hp'
    exact_mod_cast h
  · simp [bernoulliMeasure_def]
    exact_mod_cast hp

/-- Every finite prescribed open/closed bond assignment has strictly
positive probability. -/
theorem bondLaw_finitePattern_pos (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (A : Finset (Bond d)) (assignment : A → Bool) :
    0 < bondLaw d p (bondPattern A assignment) := by
  change 0 < bondLaw d p (A.restrict ⁻¹' {assignment})
  rw [← Measure.map_apply (Finset.measurable_restrict A) (measurableSet_singleton _),
    bondLaw, Measure.infinitePi_map_restrict, Measure.pi_singleton]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
    (fun i _ => (bernoulli_true_false_singleton_pos p hp hp' (assignment i)).ne'))

/-- Prescribe all bonds in a finite set and retain the other bonds. -/
def overwritePattern (A : Finset (Bond d)) (assignment : A → Bool) (ω : Config d) : Config d :=
  fun e => if he : e ∈ A then assignment ⟨e, he⟩ else ω e

theorem measurable_overwritePattern (A : Finset (Bond d)) (assignment : A → Bool) :
    Measurable (overwritePattern A assignment) := by
  apply measurable_pi_lambda
  intro e
  by_cases he : e ∈ A
  · simpa only [overwritePattern, dif_pos he] using (measurable_const : Measurable (fun _ : Config d => assignment ⟨e, he⟩))
  · simpa only [overwritePattern, dif_neg he] using measurable_pi_apply e

theorem overwritePattern_mem (A : Finset (Bond d)) (assignment : A → Bool) (ω : Config d) :
    overwritePattern A assignment ω ∈ bondPattern A assignment := by
  change A.restrict (overwritePattern A assignment ω) = assignment
  funext i
  simp [overwritePattern, i.property]

theorem overwritePattern_eq_self_of_mem {A : Finset (Bond d)} {assignment : A → Bool}
    {ω : Config d} (hw : ω ∈ bondPattern A assignment) :
    overwritePattern A assignment ω = ω := by
  funext i
  by_cases hi : i ∈ A
  · have h : ω i = assignment ⟨i, hi⟩ := congrFun hw ⟨i, hi⟩
    simpa only [overwritePattern, dif_pos hi] using h.symm
  · simp [overwritePattern, hi]

/-- Finite energy: the probability of the prescribed cylinder and a
measurable event is at least the cylinder's probability times the
event's probability whenever imposing the pattern preserves the event. -/
theorem bondLaw_pattern_inter_ge (p : unitInterval) (A : Finset (Bond d)) (assignment : A → Bool)
    (E : Set (Config d)) (hE : MeasurableSet E)
    (hpreserve : ∀ ω ∈ E, overwritePattern A assignment ω ∈ E) :
    bondLaw d p E * bondLaw d p (bondPattern A assignment) ≤
      bondLaw d p (E ∩ bondPattern A assignment) := by
  classical
  let ext : (↥((A : Set (Bond d))ᶜ) → Bool) → Config d :=
    fun w => overwritePattern A assignment (fillComplement (A : Set (Bond d)) w)
  have hmeas : Measurable ext :=
    (measurable_overwritePattern A assignment).comp (measurable_fillComplement _)
  have he : E ⊆ ((A : Set (Bond d))ᶜ).restrict ⁻¹' (ext ⁻¹' E) := by
    intro ω hω
    show ext (((A : Set (Bond d))ᶜ).restrict ω) ∈ E
    have heq : ext (((A : Set (Bond d))ᶜ).restrict ω) = overwritePattern A assignment ω := by
      funext i
      by_cases hi : i ∈ A
      · simp [ext, overwritePattern, hi]
      · simp [ext, overwritePattern, hi, fillComplement]
    rw [heq]
    exact hpreserve ω hω
  have heq : (((A : Set (Bond d))ᶜ).restrict ⁻¹' (ext ⁻¹' E)) ∩ bondPattern A assignment =
      E ∩ bondPattern A assignment := by
    ext ω
    constructor
    · intro h
      refine ⟨?_, h.2⟩
      have hf : ext (((A : Set (Bond d))ᶜ).restrict ω) = ω := by
        funext i
        by_cases hi : i ∈ A
        · have hbit := congrFun h.2 ⟨i, hi⟩
          exact (by simp [ext, overwritePattern, hi] : ext (((A : Set (Bond d))ᶜ).restrict ω) i = assignment ⟨i, hi⟩).trans hbit.symm
        · simp [ext, overwritePattern, hi, fillComplement]
      exact hf ▸ h.1
    · exact fun h => ⟨he h.1, h.2⟩
  have hind := indepFun_infinitePi_compl
    (fun _ : Bond d => bernoulliMeasure true false p) (A : Set (Bond d))
  have hfact := hind.measure_inter_preimage_eq_mul (ext ⁻¹' E) ({assignment} : Set (A → Bool))
    (hmeas hE) (measurableSet_singleton _)
  change bondLaw d p (((A : Set (Bond d))ᶜ).restrict ⁻¹' (ext ⁻¹' E) ∩ bondPattern A assignment) =
    bondLaw d p (((A : Set (Bond d))ᶜ).restrict ⁻¹' (ext ⁻¹' E)) * bondLaw d p (bondPattern A assignment) at hfact
  rw [← heq, hfact]
  exact mul_le_mul_left (measure_mono he) _

/-- Overwriting two times keeps the last assigned record. -/
theorem overwritePattern_overwrite (A : Finset (Bond d)) (a b : A → Bool) (ω : Config d) :
    overwritePattern A a (overwritePattern A b ω) = overwritePattern A a ω := by
  funext i
  by_cases hi : i ∈ A <;> simp [overwritePattern, hi]

/-- The image of a measurable event under a finite prescription is
measurable: each original bit record has a measurable inverse branch. -/
theorem measurableSet_overwritePattern_image (A : Finset (Bond d)) (a : A → Bool)
    (E : Set (Config d)) (hE : MeasurableSet E) :
    MeasurableSet (overwritePattern A a '' E) := by
  classical
  have he : overwritePattern A a '' E =
      bondPattern A a ∩ ⋃ before : A → Bool, overwritePattern A before ⁻¹' E := by
    ext ω
    constructor
    · rintro ⟨ω', hω', rfl⟩
      refine ⟨overwritePattern_mem A a ω', Set.mem_iUnion.mpr ⟨A.restrict ω', ?_⟩⟩
      change overwritePattern A (A.restrict ω') (overwritePattern A a ω') ∈ E
      rw [overwritePattern_overwrite]
      have he : overwritePattern A (A.restrict ω') ω' = ω' :=
        overwritePattern_eq_self_of_mem rfl
      rwa [he]
    · rintro ⟨ha, hb⟩
      obtain ⟨before, hb⟩ := Set.mem_iUnion.mp hb
      refine ⟨overwritePattern A before ω, hb, ?_⟩
      rw [overwritePattern_overwrite, overwritePattern_eq_self_of_mem ha]
  rw [he]
  exact (measurableSet_bondPattern A a).inter
    (MeasurableSet.iUnion (fun _ => (measurable_overwritePattern A _) hE))

/-- A fixed finite prescription sends a positive-probability
measurable event to another positive-probability event. -/
theorem bondLaw_overwrite_image_ge (p : unitInterval) (A : Finset (Bond d))
    (a : A → Bool) (E : Set (Config d)) (hE : MeasurableSet E) :
    bondLaw d p E * bondLaw d p (bondPattern A a) ≤
      bondLaw d p (overwritePattern A a '' E) := by
  let image := overwritePattern A a '' E
  let pre := overwritePattern A a ⁻¹' image
  have hm : MeasurableSet pre := (measurable_overwritePattern A a)
    (measurableSet_overwritePattern_image A a E hE)
  have hsub : E ⊆ pre := fun ω hw => ⟨ω, hw, rfl⟩
  have hstable : ∀ ω ∈ pre, overwritePattern A a ω ∈ pre := by
    intro ω hω
    change overwritePattern A a (overwritePattern A a ω) ∈ image
    rw [overwritePattern_overwrite]
    exact hω
  have he : pre ∩ bondPattern A a = image := by
    ext ω
    constructor
    · rintro ⟨hw, hc⟩
      change overwritePattern A a ω ∈ image at hw
      rwa [overwritePattern_eq_self_of_mem hc] at hw
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, overwritePattern_mem _ _ _⟩
      change overwritePattern A a (overwritePattern A a v) ∈ image
      rw [overwritePattern_overwrite]
      exact ⟨v, hv, rfl⟩
  have h := bondLaw_pattern_inter_ge p A a pre hm hstable
  rw [he] at h
  exact (mul_le_mul_left (measure_mono hsub) _).trans h

theorem bondLaw_overwrite_image_pos (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (A : Finset (Bond d)) (a : A → Bool)
    (E : Set (Config d)) (hE : MeasurableSet E) (hpos : 0 < bondLaw d p E) :
    0 < bondLaw d p (overwritePattern A a '' E) := by
  have hc := bondLaw_finitePattern_pos p hp hp' A a
  have hmul : 0 < bondLaw d p E * bondLaw d p (bondPattern A a) :=
    pos_iff_ne_zero.mpr (mul_ne_zero hpos.ne' hc.ne')
  exact hmul.trans_le (bondLaw_overwrite_image_ge p A a E hE)

end QuantumPercolation
