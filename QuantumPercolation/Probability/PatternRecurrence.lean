import QuantumPercolation.Probability.PatternProduct
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Dynamics.Ergodic.Conservative

/-! Cylinder approximation and recurrence of positive-probability
events under lattice translations. -/

open MeasureTheory ProbabilityTheory LatticeProb Set Filter
open scoped ENNReal symmDiff

namespace QuantumPercolation

variable {d : ℕ}

/-- A coordinate translate sufficiently far in the first direction
separates any finite bond record from itself. -/
theorem exists_bondTranslate_disjoint (hd : 0 < d) (S : Finset (Bond d)) :
    ∃ a : Site d, Disjoint S (S.map (bondTranslate a).toEmbedding) := by
  classical
  let k : Fin d := ⟨0, hd⟩
  let M := S.sup (fun e => (e.1 k).natAbs)
  let a : Site d := fun i => if i = k then (2*M+1 : ℕ) else 0
  refine ⟨a, Finset.disjoint_left.mpr ?_⟩
  intro e he hs
  obtain ⟨f, hf, heq⟩ := Finset.mem_map.mp hs
  have h₁ : (e.1 k).natAbs ≤ M := Finset.le_sup (f := fun e : Bond d => (e.1 k).natAbs) he
  have h₂ : (f.1 k).natAbs ≤ M := Finset.le_sup (f := fun e : Bond d => (e.1 k).natAbs) hf
  have h₃ := congrArg (fun g : Bond d => g.1 k) heq
  change a k + f.1 k = e.1 k at h₃
  simp only [a, if_pos rfl] at h₃
  omega

/-- A finite cylinder and its sufficiently distant translate are
independent under the original bond product law. -/
theorem bondCylinder_translate_indep (p : unitInterval) (S : Finset (Bond d))
    (A : Set (S → Bool)) (hA : MeasurableSet A) (a : Site d)
    (ha : Disjoint S (S.map (bondTranslate a).toEmbedding)) :
    (bondLaw d p) (cylinder S A ∩ translateConfig a ⁻¹' cylinder S A) =
      (bondLaw d p) (cylinder S A) * (bondLaw d p) (cylinder S A) := by
  let index : Bool → S → Bond d := fun flag i =>
    if flag then bondTranslate a i.val else i.val
  have hinj : Function.Injective (fun t : Bool × S => index t.1 t.2) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    cases b <;> cases c
    · exact congrArg (Prod.mk false) (Subtype.ext he)
    · have hm : i.val ∈ S.map (bondTranslate a).toEmbedding := Finset.mem_map.mpr ⟨j.val,j.property,he.symm⟩
      exact False.elim (Finset.disjoint_left.mp ha i.property hm)
    · have hm : j.val ∈ S.map (bondTranslate a).toEmbedding := Finset.mem_map.mpr ⟨i.val,i.property,he⟩
      exact False.elim (Finset.disjoint_left.mp ha j.property hm)
    · exact congrArg (Prod.mk true) (Subtype.ext ((bondTranslate a).injective he))
  have hdep : Function.Injective (fun t : (b : Bool) × S => index t.1 t.2) :=
    fun ⟨b,i⟩ ⟨c,j⟩ h => by
      have he : (b,i) = (c,j) := hinj h
      exact congrArg (fun t : Bool × S => (⟨t.1, t.2⟩ : (b : Bool) × S)) he
  have hind := (iIndepFun_infinitePi_blocks
    (μ := fun _ : Bond d => bernoulliMeasure true false p) index hdep).indepFun
      (show false ≠ true by decide)
  have hf := hind.measure_inter_preimage_eq_mul A A hA hA
  change (bondLaw d p) (cylinder S A ∩ translateConfig a ⁻¹' cylinder S A) =
    (bondLaw d p) (cylinder S A) * (bondLaw d p) (translateConfig a ⁻¹' cylinder S A) at hf
  rw [← Measure.map_apply (measurable_translateConfig a) hA.cylinder, bondLaw_map_translate] at hf
  exact hf

/-- Any measurable bond event is approximable in probability by a
finite cylinder. -/
theorem exists_bondCylinder_approx (p : unitInterval) (E : Set (Config d)) (hE : MeasurableSet E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Bond d), ∃ A : Set (S → Bool), MeasurableSet A ∧
      (bondLaw d p).real (cylinder S A ∆ E) < ε := by
  let C := measurableCylinders (fun _ : Bond d => Bool)
  have hcover : ∃ D : Set (Set (Config d)), D.Countable ∧ D ⊆ C ∧
      bondLaw d p (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨T, hT, hsmall⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := bondLaw d p) isSetRing_measurableCylinders hcover
    generateFrom_measurableCylinders.symm hE (by exact ENNReal.ofReal_pos.mpr hε)
  obtain ⟨S,A,hA,rfl⟩ := (mem_measurableCylinders T).mp hT
  refine ⟨S,A,hA, ?_⟩
  exact ENNReal.toReal_lt_of_lt_ofReal hsmall

/-- Translation-invariant measurable events have probability zero
or one. This uses cylinder approximation and independent distant
translations. -/
theorem bondLaw_translation_zero_one (hd : 0 < d) (p : unitInterval)
    (E : Set (Config d)) (hE : MeasurableSet E)
    (hinv : ∀ a : Site d, translateConfig a ⁻¹' E = E) :
    (bondLaw d p).real E = 0 ∨ (bondLaw d p).real E = 1 := by
  let μ := bondLaw d p
  let x := μ.real E
  have hx₀ : 0 ≤ x := measureReal_nonneg
  have hx₁ : x ≤ 1 := measureReal_le_one
  by_contra! hbad
  have hgap : 0 < x - x*x := by
    have h := mul_pos (lt_of_le_of_ne hx₀ (Ne.symm hbad.1))
      (sub_pos.mpr (lt_of_le_of_ne hx₁ hbad.2))
    nlinarith
  let ε := (x - x*x)/8
  have hε : 0 < ε := by positivity
  obtain ⟨S,A,hA,ha⟩ := exists_bondCylinder_approx p E hE hε
  let C : Set (Config d) := cylinder S A
  have hC : MeasurableSet C := hA.cylinder
  obtain ⟨a,ha'⟩ := exists_bondTranslate_disjoint hd S
  let D := translateConfig a ⁻¹' C
  have hD := (measurable_translateConfig a) hC
  have hstationary (B : Set (Config d)) (hB : MeasurableSet B) :
      μ.real (translateConfig a ⁻¹' B) = μ.real B := by
    rw [← map_measureReal_apply (measurable_translateConfig a) hB]
    exact congrArg (fun m : Measure (Config d) => m.real B) (bondLaw_map_translate p a)
  have hdiff : μ.real (D ∆ E) < ε := by
    rw [← hinv a, ← preimage_symmDiff]
    exact (hstationary (C ∆ E) (hC.symmDiff hE)).trans_lt ha
  have hsym : (C ∩ D) ∆ E ⊆ (C ∆ E) ∪ (D ∆ E) := by
    intro ω hω
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
    tauto
  have hCD : μ.real ((C ∩ D) ∆ E) ≤ μ.real (C ∆ E) + μ.real (D ∆ E) :=
    (measureReal_mono hsym (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hind := bondCylinder_translate_indep p S A hA a ha'
  have hind' : μ.real (C ∩ D) = μ.real C * μ.real C :=
    (congrArg ENNReal.toReal hind).trans ENNReal.toReal_mul
  have h1 := (abs_measureReal_sub_le_measureReal_symmDiff hC.nullMeasurableSet hE.nullMeasurableSet
    (μ := μ)).trans_lt ha
  have h2 := (abs_measureReal_sub_le_measureReal_symmDiff
    (hC.inter hD).nullMeasurableSet hE.nullMeasurableSet (μ := μ)).trans hCD
  rw [hind'] at h2
  have hC0 : 0 ≤ μ.real C := measureReal_nonneg
  have hC1 : μ.real C ≤ 1 := measureReal_le_one
  change |μ.real C - x| < ε at h1
  change |μ.real C * μ.real C - x| ≤ _ at h2
  have h3 : |μ.real C * μ.real C - x*x| < 2*ε := by
    rw [show μ.real C * μ.real C - x*x = (μ.real C - x)*(μ.real C + x) by ring,
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ μ.real C+x)]
    have hm := mul_le_mul_of_nonneg_left (show μ.real C + x ≤ 2 by linarith) (abs_nonneg (μ.real C-x))
    linarith
  have h4 := abs_sub_le x (μ.real C * μ.real C) (x*x)
  rw [abs_sub_comm x (μ.real C * μ.real C)] at h4
  have h5 := h2.trans_lt (add_lt_add ha hdiff)
  unfold ε at *
  rw [abs_of_pos hgap] at h4
  linarith

theorem measurePreserving_translateConfig (p : unitInterval) (a : Site d) :
    MeasurePreserving (translateConfig a) (bondLaw d p) (bondLaw d p) :=
  ⟨measurable_translateConfig a, bondLaw_map_translate p a⟩

theorem iterate_translateConfig (v : Site d) (n : ℕ) (ω : Config d) :
    (translateConfig v)^[n] ω = translateConfig (n • v) ω := by
  induction n with
  | zero => funext e; simp [translateConfig, bondTranslate]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← translateConfig_add, succ_nsmul, add_comm]

/-- Any measurable positive-probability event occurs at infinitely many
translates almost surely. The translation-invariant occurrence event
has probability one, and Poincaré recurrence gives infinitely many
distinct translates along a coordinate direction. -/
theorem ae_infinite_translate_occurrences (hd : 0 < d) (p : unitInterval)
    (E : Set (Config d)) (hE : MeasurableSet E) (hpos : 0 < (bondLaw d p).real E) :
    ∀ᵐ ω ∂bondLaw d p, Set.Infinite {a : Site d | translateConfig a ω ∈ E} := by
  let μ := bondLaw d p
  let U : Set (Config d) := ⋃ a : Site d, translateConfig a ⁻¹' E
  have hU : MeasurableSet U := MeasurableSet.iUnion fun a => (measurable_translateConfig a) hE
  have hinv (a : Site d) : translateConfig a ⁻¹' U = U := by
    ext ω
    simp only [U, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b+a, (translateConfig_add b a ω).symm ▸ hb⟩
    · rintro ⟨b, hb⟩
      refine ⟨b-a, ?_⟩
      rw [← translateConfig_add, sub_add_cancel]
      exact hb
  have he : E ⊆ U := fun ω hw => Set.mem_iUnion.mpr ⟨0, by
    change translateConfig 0 ω ∈ E
    have he : translateConfig 0 ω = ω := by funext e; simp [translateConfig, bondTranslate]
    rw [he]
    exact hw⟩
  have hμU : μ.real U = 1 := by
    rcases bondLaw_translation_zero_one hd p U hU hinv with h|h
    · exact False.elim (hpos.not_ge (h ▸ measureReal_mono he (measure_ne_top μ _)))
    · exact h
  have hUae : ∀ᵐ ω ∂μ, ω ∈ U := by
    have he : μ U = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, hμU, ENNReal.ofReal_one]
    have hz : μ Uᶜ = 0 := by rw [measure_compl hU (measure_ne_top μ _), measure_univ, he]; simp
    simpa only [Set.mem_compl_iff, not_not] using (measure_eq_zero_iff_ae_notMem.mp hz)
  let k : Fin d := ⟨0, hd⟩
  let v : Site d := fun i => if i = k then 1 else 0
  have hrec := (measurePreserving_translateConfig p v).conservative.ae_mem_imp_frequently_image_mem
    hE.nullMeasurableSet
  have hrec' : ∀ᵐ ω ∂μ, ∀ a : Site d, translateConfig a ω ∈ E →
      ∃ᶠ n : ℕ in atTop, translateConfig (n • v + a) ω ∈ E := by
    apply ae_all_iff.mpr
    intro a
    have h := (measurePreserving_translateConfig p a).quasiMeasurePreserving.ae hrec
    filter_upwards [h] with ω hw he
    exact (hw he).mono fun n hn => by
      rw [iterate_translateConfig, ← translateConfig_add] at hn
      exact hn
  filter_upwards [hUae, hrec'] with ω hω hr
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hω
  have hfre := hr a ha
  have hinj : Function.Injective (fun n : ℕ => n • v + a) := by
    intro i j h
    have he := congrFun h k
    simp [v, Pi.add_apply, nsmul_eq_mul] at he
    omega
  intro hfin
  have hf : Set.Finite ((fun n : ℕ => n • v + a) ⁻¹'
      {x : Site d | translateConfig x ω ∈ E}) := hfin.preimage hinj.injOn
  exact hf.not_infinite (Nat.frequently_atTop_iff_infinite.mp hfre)

end QuantumPercolation
