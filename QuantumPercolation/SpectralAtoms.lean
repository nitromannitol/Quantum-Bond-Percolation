import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! The scalar measure argument in §3.3, Step 2. A finite disjoint refinement
of small open neighborhoods suffices in place of exactly equal masses. -/

namespace QuantumPercolation
open MeasureTheory Set
open scoped ENNReal Function
variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def atoms : Set ℝ := {x | 0 < μ {x}}

theorem countable_atoms : (atoms μ).Countable :=
  Measure.countable_meas_level_set_pos (μ := μ) (measurable_id (α := ℝ))

theorem diffuse_remainder_null {I : Set ℝ} (hI : IsCompact I) {C : ℝ}
    (h : ∀ (ι : Type) [Fintype ι] (A : ι → Set ℝ),
      (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ I) → Pairwise (Disjoint on A) →
      ∑ i, Real.sqrt (μ.real (A i)) ≤ C) :
    μ (I \ atoms μ) = 0 := by
  classical
  let S := I \ atoms μ
  have hs : MeasurableSet S := hI.measurableSet.diff (countable_atoms μ).measurableSet
  let ν := μ.restrict S
  have hz (x : ℝ) : ν {x} = 0 := by
    rw [show ν = μ.restrict S from rfl, Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ S
    · exact measure_mono_null inter_subset_left (not_lt.mp hx.2 |>.antisymm bot_le)
    · simp [singleton_inter_eq_empty.mpr hx]
  suffices ∀ ε : ℝ, 0 < ε → μ.real S ≤ ε * C by
    by_contra hn
    have hp : 0 < μ.real S := ENNReal.toReal_pos hn (measure_ne_top μ S)
    have hc : 0 ≤ C := by
      have hh := h Empty (fun _ => ∅) (by simp) (by simp) (by simp [Pairwise])
      simpa using hh
    let ε := μ.real S / (C + 1)
    have he : 0 < ε := div_pos hp (by linarith)
    have heq : ε * (C + 1) = μ.real S := div_mul_cancel₀ _ (by linarith)
    nlinarith [this ε he]
  intro ε hε
  have small (x : ℝ) : ∃ U : Set ℝ, {x} ⊆ U ∧ IsOpen U ∧ ν U < ENNReal.ofReal (ε ^ 2) :=
    Set.exists_isOpen_lt_of_lt _ _ (by rw [hz]; positivity)
  choose U hx ho hm using small
  obtain ⟨t, ht⟩ := hI.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr ⟨x,hx x rfl⟩)
  letI : LocallyFiniteOrderBot t := LocallyFiniteOrderBot.ofIic _ (fun i => Finset.univ.filter (· ≤ i)) (by simp)
  let f (i : t) := U i.val ∩ S
  let A := disjointed f
  have hA (i : t) : MeasurableSet (A i) := by
    have hf (j : t) : MeasurableSet (f j) := (ho _).measurableSet.inter hs
    rw [show A = disjointed f from rfl, disjointed_eq_inter_compl]
    exact (hf i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hf j).compl)
  have hsub (i : t) : A i ⊆ I := fun _ hy => (disjointed_subset f i hy).2.1
  have hcov : S ⊆ ⋃ i, A i := by
    unfold A
    rw [iUnion_disjointed]
    intro x hxs
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hxs.1)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩, hxi, hxs⟩
  calc
    μ.real S ≤ μ.real (⋃ i, A i) := measureReal_mono hcov
    _ = ∑ i, μ.real (A i) := measureReal_iUnion_fintype (disjoint_disjointed f) hA
    _ ≤ ∑ i, ε * Real.sqrt (μ.real (A i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : μ.real (A i) ≤ ε ^ 2 := by
        refine (measureReal_mono (disjointed_subset f i)).trans ?_
        change μ.real (U i.val ∩ S) ≤ _
        rw [← measureReal_restrict_apply (ho _).measurableSet]
        exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hm i.val).le)
      have hr := Real.sqrt_le_iff.mpr ⟨hε.le, hi⟩
      simpa only [Real.mul_self_sqrt measureReal_nonneg] using
        mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (μ.real (A i)))
    _ ≤ ε * C := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h t A hA hsub (disjoint_disjointed f)) hε.le

end QuantumPercolation
