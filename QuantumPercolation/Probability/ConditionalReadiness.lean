import QuantumPercolation.Probability.ConditionalBlocks
import QuantumPercolation.Probability.CountingReadiness
import Mathlib.MeasureTheory.Measure.Real

/-! The nonreadiness probability for local child tests on a product space. -/

open MeasureTheory ProbabilityTheory

namespace QuantumPercolation

variable {I ι γ : Type*} [MeasurableSpace γ]

/-- Local events determined by pairwise disjoint deterministic blocks
factor under the original product law. -/
theorem measureReal_local_inter_eq_prod (μ : ι → Measure γ)
    [∀ i, IsProbabilityMeasure (μ i)] (sites : Finset I) (block : I → Finset ι)
    (event : ∀ i, Set (block i → γ)) (hmeas : ∀ i, MeasurableSet (event i))
    (hdisj : (sites : Set I).Pairwise fun i j => Disjoint (block i) (block j)) :
    (Measure.infinitePi μ).real {w | ∀ i ∈ sites, (block i).restrict w ∈ event i} =
      ∏ i ∈ sites, (Measure.infinitePi μ).real {w | (block i).restrict w ∈ event i} := by
  classical
  let index (i : sites) (j : block i.val) := j.val
  have hinj : Function.Injective (fun j : (i : sites) × block i.val => index j.1 j.2) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    change i.val = j.val at h
    by_cases hab : a = b
    · subst b
      exact congrArg (Sigma.mk a) (Subtype.ext h)
    · exfalso
      have hne : a.val ≠ b.val := fun he => hab (Subtype.ext he)
      exact Finset.disjoint_left.mp (hdisj a.property b.property hne)
        i.property (show i.val ∈ block b.val from h.symm ▸ j.property)
  have hind := iIndepFun_infinitePi_blocks (μ := μ) index hinj
  have h := hind.measure_inter_preimage_eq_mul (Finset.univ : Finset sites)
    (sets := fun i => event i.val) (fun i _ => hmeas i.val)
  have hset : {w : ι → γ | ∀ i ∈ sites, (block i).restrict w ∈ event i} =
      ⋂ i ∈ (Finset.univ : Finset sites),
        (fun w : ι → γ => (block i.val).restrict w) ⁻¹' event i.val := by
    ext w
    simp
  rw [hset, measureReal_def]
  change (Measure.infinitePi μ (⋂ i ∈ (Finset.univ : Finset sites),
    (fun w j => w (index i j)) ⁻¹' event i.val)).toReal = _
  rw [h, ENNReal.toReal_prod]
  exact sites.prod_coe_sort (fun i => (Measure.infinitePi μ).real
    {w | (block i).restrict w ∈ event i})

/-- The candidate sites at which the local event occurs for the sample. -/
noncomputable def localExceptional (candidate : Finset I) (block : I → Finset ι)
    (event : ∀ x, Set (block x → γ)) (w : ι → γ) : Finset I := by
  classical
  exact candidate.filter (fun x => (block x).restrict w ∈ event x)

/-- Nonreadiness is controlled by a union over deterministic separated
subsets of the parent neighborhood. The local events need not be
independent at nearby sites. -/
theorem measureReal_nonready_le [DecidableEq I] (μ : ι → Measure γ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (candidate : Finset I) (near : I → I → Prop) [DecidableRel near]
    (hrefl : ∀ x, near x x) (hsymm : ∀ ⦃x y⦄, near x y → near y x)
    {B k : ℕ} (hB : 0 < B) (hball : ∀ x ∈ candidate, (candidate.filter (near x)).card ≤ B)
    (block : I → Finset ι) (event : ∀ x, Set (block x → γ)) (hmeas : ∀ x, MeasurableSet (event x))
    (hdisj : ∀ x ∈ candidate, ∀ y ∈ candidate, ¬ near x y → Disjoint (block x) (block y))
    {pbad : ℝ} (hpbad : 0 ≤ pbad)
    (hprob : ∀ x ∈ candidate,
      (Measure.infinitePi μ).real {w | (block x).restrict w ∈ event x} ≤ pbad) :
    (Measure.infinitePi μ).real
      {w | B * k ≤ (localExceptional candidate block event w).card} ≤
        ((candidate.card : ℝ) * pbad) ^ k := by
  classical
  let P := Measure.infinitePi μ
  let lists := (candidate.powersetCard k).filter
    (fun t : Finset I => (t : Set I).Pairwise fun x y => ¬ near x y)
  let localEvent (t : Finset I) := {w : ι → γ | ∀ i ∈ t, (block i).restrict w ∈ event i}
  calc
    _ ≤ P.real (⋃ t ∈ lists, localEvent t) := by
      refine measureReal_mono ?_ (measure_ne_top P _)
      intro w hcard
      let s := localExceptional candidate block event w
      have hsc : s ⊆ candidate := Finset.filter_subset _ _
      obtain ⟨t, hts, htcard, hsep⟩ := FiniteLaw.exists_separated_subset near hrefl hsymm hB k s
        (fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ hsc)).trans
          (hball x (hsc hx))) hcard
      refine Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hts.trans hsc, htcard⟩, hsep⟩, ?_⟩
      intro i hi
      exact (Finset.mem_filter.mp (hts hi)).2
    _ ≤ ∑ t ∈ lists, P.real (localEvent t) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ lists, pbad ^ k := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hmem, hsep⟩ := Finset.mem_filter.mp ht
      obtain ⟨hts, htcard⟩ := Finset.mem_powersetCard.mp hmem
      change P.real {w | ∀ i ∈ t, (block i).restrict w ∈ event i} ≤ _
      have hd : (t : Set I).Pairwise fun i j => Disjoint (block i) (block j) := by
        intro i hi j hj hij
        exact hdisj i (hts hi) j (hts hj) (hsep hi hj hij)
      rw [measureReal_local_inter_eq_prod μ t block event hmeas hd]
      calc
        _ ≤ ∏ _ ∈ t, pbad := Finset.prod_le_prod (fun _ _ => measureReal_nonneg)
          (fun i hi => hprob i (hts hi))
        _ = _ := by rw [Finset.prod_const, htcard]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hpbad _)
      exact_mod_cast (Finset.card_filter_le _ _).trans
        (by rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _)

end QuantumPercolation
