import QuantumPercolation.Finite.SchurComparison

/-! The sign and strictness step in the matrix comparison of Section 5.3. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

variable {o : Type*} [Fintype o] [DecidableEq o]

omit [Fintype o] in
/-- If the tail square sum is bounded by a strict fraction of the
marked square sum, the difference is nonnegative and can vanish only
when all marked and tail coordinates vanish. -/
theorem signed_square_nonneg_and_eq_zero (mark tail : Finset o) (v : o → ℝ)
    {η : ℝ} (hη : η < 1)
    (h : ∑ i ∈ tail, (v i) ^ 2 ≤ η * ∑ i ∈ mark, (v i) ^ 2) :
    0 ≤ (∑ i ∈ mark, (v i) ^ 2) - ∑ i ∈ tail, (v i) ^ 2 ∧
      ((∑ i ∈ mark, (v i) ^ 2) - ∑ i ∈ tail, (v i) ^ 2 = 0 →
        ∀ i ∈ mark ∪ tail, v i = 0) := by
  have hM : 0 ≤ ∑ i ∈ mark, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨sub_nonneg.mpr (h.trans (mul_le_of_le_one_left hM hη.le)), ?_⟩
  intro hz
  have heq := sub_eq_zero.mp hz
  have hm : ∑ i ∈ mark, (v i) ^ 2 = 0 := by
    by_contra hne
    have hp : 0 < ∑ i ∈ mark, (v i) ^ 2 := lt_of_le_of_ne hM (Ne.symm hne)
    have hlt := h.trans_lt (mul_lt_mul_of_pos_right hη hp)
    rw [one_mul] at hlt
    exact hlt.ne heq.symm
  have ht := heq.symm.trans hm
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp hm i hi)
  · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp ht i hi)

omit [Fintype o] [DecidableEq o] in
/-- The uniform coordinate tail estimate implies the square-sum
hypothesis using the number of tail coordinates. -/
theorem tail_square_le_of_coordinate_bound (mark tail : Finset o) (v : o → ℝ)
    {j : o} (hj : j ∈ mark) {c : ℝ}
    (h : ∀ i ∈ tail, |v i| ≤ c * |v j|) :
    ∑ i ∈ tail, (v i) ^ 2 ≤ (tail.card : ℝ) * c ^ 2 * ∑ i ∈ mark, (v i) ^ 2 := by
  have hb : ∀ i ∈ tail, (v i) ^ 2 ≤ c ^ 2 * (v j) ^ 2 := by
    intro i hi
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
    simpa only [mul_pow, sq_abs] using hsq
  calc
    _ ≤ ∑ _ ∈ tail, c ^ 2 * (v j) ^ 2 := Finset.sum_le_sum hb
    _ = (tail.card : ℝ) * c ^ 2 * (v j) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) hj) (by positivity)

variable {e : Type*} [Fintype e] [DecidableEq e]

/-- For a signed activation with +1 on the marks and -1 on the tail, the
quadratic form is the difference of the two free-field square sums. -/
theorem evenSquare_signed_quadratic (B : Matrix e o ℝ) (mark tail : Finset o) (x : e → ℝ) :
    (evenSquare B (fun i => (if i ∈ mark then (1 : ℝ) else 0) -
      (if i ∈ tail then 1 else 0))).toQuadraticForm' x =
      (∑ i ∈ mark, ((B.transpose *ᵥ x) i) ^ 2) - ∑ i ∈ tail, ((B.transpose *ᵥ x) i) ^ 2 := by
  rw [evenSquare_quadratic_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  congr 1 <;> rw [← Finset.sum_filter] <;> simp

end QuantumPercolation.Finite
