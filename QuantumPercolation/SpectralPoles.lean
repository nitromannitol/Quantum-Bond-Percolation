import QuantumPercolation.SpectralTestPoints
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Clearing precisely the visible poles of the real boundary column (§3.1). -/

namespace QuantumPercolation
open Polynomial Set
noncomputable section
variable {β : Type} [Fintype β] (s : Finset ℝ) (v : ℝ → β → ℝ)

def denominator := ∏ t ∈ s, (X - C t)

def numerator (i : β) := ∑ t ∈ s, C (v t i) * denominator (s.erase t)

def boundaryColumn (z : ℝ) (i : β) := ∑ t ∈ s, v t i / (z - t)

def boundaryPolynomial (τ : ℝ) :=
  (∑ i, (numerator s v i) ^ 2) - C (τ ^ 2) * (denominator s) ^ 2

theorem degree_denominator : (denominator s).natDegree ≤ s.card := by
  unfold denominator
  refine (natDegree_prod_le _ _).trans ?_
  simp

theorem degree_boundaryPolynomial (τ : ℝ) :
    (boundaryPolynomial s v τ).natDegree ≤ 2 * s.card := by
  have hn (i : β) : (numerator s v i).natDegree ≤ s.card := by
    apply natDegree_sum_le_of_forall_le
    intro t _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (degree_denominator _).trans (Finset.card_le_card (Finset.erase_subset _ _))
  unfold boundaryPolynomial
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_sum_le_of_forall_le
    intro i _
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (hn i)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, natDegree_pow]
    exact Nat.mul_le_mul_left _ (degree_denominator s)

@[simp] theorem eval_denominator_eq_zero (z : ℝ) :
    (denominator s).eval z = 0 ↔ z ∈ s := by
  simp [denominator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

omit [Fintype β] in
theorem eval_numerator_pole {z : ℝ} (hz : z ∈ s) (i : β) :
    (numerator s v i).eval z = v z i * (denominator (s.erase z)).eval z := by
  rw [numerator, eval_finsetSum, Finset.sum_eq_single_of_mem z hz]
  · simp
  · intro t _ ht
    rw [eval_mul, (eval_denominator_eq_zero _ z).mpr (Finset.mem_erase.mpr ⟨ht.symm,hz⟩),
      mul_zero]

theorem strict_at_visible_pole {z : ℝ} (hz : z ∈ s) (hv : ∃ i, v z i ≠ 0) (τ : ℝ) :
    0 < (boundaryPolynomial s v τ).eval z := by
  obtain ⟨i, hi⟩ := hv
  simp only [boundaryPolynomial, eval_sub, eval_finsetSum, eval_pow, eval_mul,
    (eval_denominator_eq_zero s z).mpr hz, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, sub_zero]
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero ?_⟩
  rw [eval_numerator_pole s v hz]
  exact mul_ne_zero hi (by simp)

omit [Fintype β] in
theorem eval_numerator_regular {z : ℝ} (hz : z ∉ s) (i : β) :
    (numerator s v i).eval z = boundaryColumn s v z i * (denominator s).eval z := by
  rw [numerator, eval_finsetSum, boundaryColumn, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have he : denominator s = (X - C t) * denominator (s.erase t) :=
    (Finset.mul_prod_erase _ _ ht).symm
  have hzt : z - t ≠ 0 := sub_ne_zero.mpr (fun e => hz (e.symm ▸ ht))
  rw [he, eval_mul, eval_C, eval_mul, eval_sub, eval_X, eval_C]
  field_simp

theorem boundaryPolynomial_regular {z : ℝ} (hz : z ∉ s) (τ : ℝ) :
    0 ≤ (boundaryPolynomial s v τ).eval z ↔ τ ^ 2 ≤ ∑ i, (boundaryColumn s v z i) ^ 2 := by
  have h : 0 < ((denominator s).eval z) ^ 2 :=
    sq_pos_of_ne_zero (mt (eval_denominator_eq_zero _ _).mp hz)
  simp only [boundaryPolynomial, eval_sub, eval_finsetSum, eval_pow, eval_mul, eval_C,
    eval_numerator_regular s v hz, mul_pow, ← Finset.sum_mul, sub_nonneg]
  exact mul_le_mul_iff_left₀ h

end
end QuantumPercolation
