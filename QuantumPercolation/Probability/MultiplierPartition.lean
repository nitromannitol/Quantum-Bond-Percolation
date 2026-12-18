import QuantumPercolation.Probability.MultiplierProjection
import QuantumPercolation.SpectralColumns
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Approximation of the envelope by a countable interval algebra. -/

namespace QuantumPercolation

open MeasureTheory Set Filter
open scoped ENNReal symmDiff InnerProductSpace Function

namespace Resolution
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)

theorem proj_sub_norm_sq (A B : Set ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (u : Waves ι) :
    ‖S.proj A ha u - S.proj B hb u‖^2 = (S.mass u).real (A ∆ B) := by
  have h := S.apply_norm_sq (fun t =>
    A.indicator (fun _ => (1:ℂ)) t - B.indicator (fun _ => (1:ℂ)) t)
    (bounded_sub (bounded_indicator_const A ha 1) (bounded_indicator_const B hb 1)) u
  rw [S.apply_sub _ _ (bounded_indicator_const A ha 1) (bounded_indicator_const B hb 1),
    S.indicator_apply_eq_proj A ha, S.indicator_apply_eq_proj B hb, sub_apply] at h
  refine h.trans ?_
  have he : (fun t => ‖A.indicator (fun _ => (1:ℂ)) t -
      B.indicator (fun _ => (1:ℂ)) t‖^2) = (A ∆ B).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases h₁ : t ∈ A <;> by_cases h₂ : t ∈ B <;>
      simp [h₁, h₂, mem_symmDiff]
  rw [he, integral_indicator_const 1 (ha.symmDiff hb)]
  simp

variable [DecidableEq ι]

theorem proj_entry_norm_le_add (A B : Set ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (x y : ι) :
    ‖S.proj A ha (delta y) x‖ ≤ ‖S.proj B hb (delta y) x‖ +
      Real.sqrt ((S.mass (delta y)).real (A ∆ B)) := by
  have h := norm_sub_norm_le (S.proj A ha (delta y) x) (S.proj B hb (delta y) x)
  have h' := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (S.proj A ha (delta y) - S.proj B hb (delta y)) x
  have he : ‖S.proj A ha (delta y) - S.proj B hb (delta y)‖ =
      Real.sqrt ((S.mass (delta y)).real (A ∆ B)) := by
    rw [← S.proj_sub_norm_sq A B ha hb, Real.sqrt_sq (norm_nonneg _)]
  rw [he] at h'
  linarith [h.trans h']

/-- Bounding the sum of projection entries for all finite disjoint
measurable families suffices to bound the complete Borel envelope. -/
theorem envelope_le_of_partition_bound {I : Set ℝ} (hI : MeasurableSet I) (x y : ι) {M : ℝ}
    (hM : ∀ (α : Type) [Fintype α] (A : α → Set ℝ) (ha : ∀ i, MeasurableSet (A i)),
      (∀ i, A i ⊆ I) → Pairwise (Disjoint on A) → ∑ i, ‖S.proj (A i) (ha i) (delta y) x‖ ≤ M) :
    S.envelope I x y ≤ M := by
  classical
  haveI : Nonempty {f // Admissible I f} :=
    ⟨⟨fun _ => 0, measurable_const, by simp⟩⟩
  apply ciSup_le
  intro f
  let K : Set ℂ := {z | ‖z‖ ≤ 1}
  have h0 : (0:ℂ) ∈ K := by simp [K]
  let g (n : ℕ) := SimpleFunc.approxOn f.val f.property.1 K 0 h0 n
  let F (n : ℕ) := I.indicator (g n : ℝ → ℂ)
  have hF (n : ℕ) : Admissible I (F n) := by
    refine ⟨(g n).measurable.indicator hI, fun t => ?_, fun t ht => indicator_of_notMem ht _⟩
    by_cases ht : t ∈ I
    · simp only [F, indicator_of_mem ht]
      exact SimpleFunc.approxOn_mem f.property.1 h0 n t
    · simp [F, ht]
  have hb : ∀ᵐ t ∂S.mass (delta y), ∀ n, ‖F n t - f.val t‖ ≤ 2 :=
    ae_of_all _ fun t n => (norm_sub_le _ _).trans (by linarith [(hF n).2.1 t, f.property.2.1 t])
  have hl : ∀ᵐ t ∂S.mass (delta y), Tendsto (fun n => F n t) atTop (nhds (f.val t)) := by
    apply ae_of_all
    intro t
    by_cases ht : t ∈ I
    · simpa only [F, indicator_of_mem ht] using SimpleFunc.tendsto_approxOn f.property.1 h0
        (subset_closure (show f.val t ∈ K from f.property.2.1 t))
    · simp only [F, indicator_of_notMem ht, f.property.2.2 t ht]
      exact tendsto_const_nhds
  have hlim := (S.tendsto_apply_entry f.property.bounded (fun n => (hF n).bounded)
    (delta y) x (by norm_num : (0:ℝ) ≤ 2) hb hl).norm
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  let α := (g n).range
  let A (i : α) := I ∩ (g n) ⁻¹' {i.val}
  have ha (i : α) : MeasurableSet (A i) :=
    hI.inter ((g n).measurable (measurableSet_singleton _))
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hi hj
    exact hij (Subtype.ext (hi.2.symm.trans hj.2))
  have he : F n = fun t => ∑ i : α, (A i).indicator (fun _ => i.val) t := by
    funext t
    by_cases ht : t ∈ I
    · let i : α := ⟨g n t, (g n).mem_range_self t⟩
      simp only [F, indicator_of_mem ht]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
        indicator_of_mem (show t ∈ A i from ⟨ht,rfl⟩)]
      intro j _ hj
      exact indicator_of_notMem (fun h => hj (Subtype.ext h.2.symm)) _
    · simp only [F, indicator_of_notMem ht]
      rw [Finset.sum_eq_zero]
      exact fun i _ => indicator_of_notMem (fun h => ht h.1) _
  have hcoef (i : α) : ‖i.val‖ ≤ 1 := by
    obtain ⟨t, ht⟩ := SimpleFunc.mem_range.mp i.property
    rw [← ht]
    exact SimpleFunc.approxOn_mem f.property.1 h0 n t
  rw [S.apply_congr (hF n).bounded (he ▸ (hF n).bounded) he,
    S.simple α A ha (fun i => i.val), ← inner_delta, _root_.sum_apply, inner_sum]
  simp only [_root_.smul_apply, inner_smul_right, inner_delta]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (hM α A ha (fun _ => inter_subset_left) hdisj))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hcoef i)

end Resolution

def intervalAlgebra (I : Set ℝ) : Set (Set ℝ) :=
  generateSetAlgebra (insert I (⋃ a : ℚ, {Iic (a:ℝ)}))

theorem intervalAlgebra_isSetAlgebra (I : Set ℝ) : IsSetAlgebra (intervalAlgebra I) :=
  isSetAlgebra_generateSetAlgebra

theorem intervalAlgebra_countable (I : Set ℝ) : (intervalAlgebra I).Countable :=
  countable_generateSetAlgebra ((countable_iUnion fun _ : ℚ => countable_singleton _).insert _)

theorem intervalAlgebra_generates {I : Set ℝ} (hI : MeasurableSet I) :
    borel ℝ = MeasurableSpace.generateFrom (intervalAlgebra I) := by
  unfold intervalAlgebra
  rw [generateFrom_generateSetAlgebra_eq]
  apply le_antisymm
  · rw [Real.borel_eq_generateFrom_Iic_rat]
    exact MeasurableSpace.generateFrom_mono (subset_insert _ _)
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    rcases mem_insert_iff.mp hA with rfl | hA
    · exact hI
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hA
      rw [mem_singleton_iff.mp ha]
      exact measurableSet_Iic

theorem intervalAlgebra_measurable {I : Set ℝ} (hI : MeasurableSet I) {A : Set ℝ}
    (hA : A ∈ intervalAlgebra I) : MeasurableSet A := by
  change @MeasurableSet ℝ (borel ℝ) A
  rw [intervalAlgebra_generates hI]
  exact MeasurableSpace.measurableSet_generateFrom hA

theorem intervalAlgebra_self (I : Set ℝ) : I ∈ intervalAlgebra I :=
  self_subset_generateSetAlgebra (mem_insert _ _)

end QuantumPercolation
