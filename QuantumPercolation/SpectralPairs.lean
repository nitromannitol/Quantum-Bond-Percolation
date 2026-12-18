import QuantumPercolation.SpectralTestPoints
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring
import Mathlib.Probability.Independence.Basic

/-! The two-box estimate in §3.1 for finite independent samples. -/

namespace QuantumPercolation
open MeasureTheory ProbabilityTheory Set Polynomial

variable {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [Fintype α] [Fintype β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}

theorem random_test_bound (hx : Measurable X) (hind : IndepFun X Y μ)
    (E : α → Finset ℝ) (B : β → Set ℝ) {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i, (E i).card ≤ N) (hb : ∀ t, μ.real {ω | t ∈ B (Y ω)} ≤ δ) :
    μ.real {ω | ∃ t ∈ E (X ω), t ∈ B (Y ω)} ≤ N * δ := by
  classical
  let U (i : α) : Set β := {j | ∃ t ∈ E i, t ∈ B j}
  have hU (i : α) : μ.real (Y ⁻¹' U i) ≤ N * δ := by
    calc
      _ ≤ μ.real (⋃ t ∈ E i, {ω | t ∈ B (Y ω)}) := by
        refine measureReal_mono ?_ (measure_ne_top μ _)
        intro ω h
        obtain ⟨t, ht, ht'⟩ := h
        exact mem_iUnion₂.mpr ⟨t,ht,ht'⟩
      _ ≤ ∑ t ∈ E i, μ.real {ω | t ∈ B (Y ω)} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ E i, δ := Finset.sum_le_sum fun t _ => hb t
      _ ≤ N * δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast he i) hδ
  calc
    _ ≤ μ.real (⋃ i, X ⁻¹' {i} ∩ Y ⁻¹' U i) :=
      measureReal_mono fun ω h => mem_iUnion.mpr ⟨X ω,rfl,h⟩
    _ ≤ ∑ i, μ.real (X ⁻¹' {i} ∩ Y ⁻¹' U i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, μ.real (X ⁻¹' {i}) * (N * δ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton _) (Set.toFinite _).measurableSet, ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (hU i) ENNReal.toReal_nonneg
    _ = _ := by
      rw [← Finset.sum_mul, sum_measureReal_preimage_singleton _
        (fun i _ => hx (measurableSet_singleton i))]
      simp

theorem polynomial_pair_bound (hx : Measurable X) (hy : Measurable Y) (hind : IndepFun X Y μ)
    (p : α → ℝ[X]) (q : β → ℝ[X]) {a b δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ)
    (hp : ∀ i, (p i).natDegree ≤ n) (hq : ∀ j, (q j).natDegree ≤ n)
    (h₁ : ∀ t ∈ Icc a b, μ.real {ω | t ∈ polynomialBad a b (p (X ω))} ≤ δ)
    (h₂ : ∀ t ∈ Icc a b, μ.real {ω | t ∈ polynomialBad a b (q (Y ω))} ≤ δ) :
    μ.real {ω | (polynomialBad a b (p (X ω)) ∩ polynomialBad a b (q (Y ω))).Nonempty} ≤
      2 * (n + 1 : ℝ) * δ := by
  have hl := random_test_bound hx hind (fun i => testPoints a (p i))
    (fun j => polynomialBad a b (q j)) (N := n+1) hδ
    (fun i => (card_testPoints _ _).trans (Nat.add_le_add_right (hp i) 1))
    (fun t => by
      by_cases h : t ∈ Icc a b
      · exact h₂ t h
      · simp only [polynomialBad, mem_setOf_eq, h, false_and, setOf_false, measureReal_empty]
        exact hδ)
  have hr := random_test_bound hy hind.symm (fun j => testPoints a (q j))
    (fun i => polynomialBad a b (p i)) (N := n+1) hδ
    (fun j => (card_testPoints _ _).trans (Nat.add_le_add_right (hq j) 1))
    (fun t => by
      by_cases h : t ∈ Icc a b
      · exact h₁ t h
      · simp only [polynomialBad, mem_setOf_eq, h, false_and, setOf_false, measureReal_empty]
        exact hδ)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hl hr).trans ?_))
  · exact fun ω h => bad_intersection_test h
  · push_cast
    exact le_of_eq (by ring)

end QuantumPercolation
