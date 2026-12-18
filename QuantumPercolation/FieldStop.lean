import QuantumPercolation.FieldMax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Absorption at the stopping layer and the signed sum of squares. -/

namespace QuantumPercolation
variable {ι : Type*} [DecidableEq ι] {A δ : ℝ} {U M T : Finset ι} {w v : ι → ℝ}

theorem stop_absorb {x y z b : ℝ} (ha : 1 ≤ A) (hd : 0 < δ)
    (hs : 12 * A^2 * Real.sqrt δ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : x ≤ y + 2*A*y) (hstop : Real.sqrt δ * y ≤ b)
    (hr : b ≤ z + (A*z + 2*δ*A*x)) :
    δ * x ≤ 12*A^2*Real.sqrt δ*z := by
  have ha' : 0 < A := by linarith
  have h1 : x ≤ 3*A*y := by nlinarith
  have h2 : b ≤ 2*A*(z + δ*x) := by nlinarith
  have h3 : Real.sqrt δ * x ≤ 6*A^2*(z + δ*x) := calc
    _ ≤ Real.sqrt δ * (3*A*y) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3*A*(Real.sqrt δ*y) := by ring
    _ ≤ 3*A*(2*A*(z + δ*x)) := mul_le_mul_of_nonneg_left (hstop.trans h2) (by positivity)
    _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg δ)
  rw [← mul_assoc, Real.mul_self_sqrt hd.le] at h4
  linarith only [h4,mul_le_mul_of_nonneg_right hs (show 0 ≤ δ*x by positivity)]

theorem stop_tail (ha : 1 ≤ A) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hs : 12 * A^2 * Real.sqrt δ ≤ 1)
    (hstop : Real.sqrt δ * fieldMax U w ≤ fieldMax M w)
    (hf : ∀ i ∈ U ∪ M, |v i - w i| ≤ 2*A * fieldMax (U ∪ M) w)
    (hr : ∀ i ∈ M, |w i - v i| ≤ A*fieldMax M v + 2*δ*A * fieldMax (U ∪ M) v)
    (ht : ∀ i ∈ T, |v i| ≤ δ * fieldMax U v) :
    fieldMax T v ≤ 12*A^2*Real.sqrt δ * fieldMax M v := by
  have ha' : 0 < A := by linarith
  have hu := fieldMax_nonneg (U ∪ M) w
  have hv := fieldMax_nonneg (U ∪ M) v
  have hm := fieldMax_nonneg M v
  have hstop' : Real.sqrt δ * fieldMax (U ∪ M) w ≤ fieldMax M w := by
    rw [fieldMax_union,mul_max_of_nonneg _ _ (Real.sqrt_nonneg δ)]
    exact max_le hstop (mul_le_of_le_one_left (fieldMax_nonneg _ _) (Real.sqrt_le_one.mpr hd1))
  refine le_trans ?_ (stop_absorb ha hd hs hv hu hm (fieldMax_le_add_of_sub (by positivity) hf)
    hstop' (fieldMax_le_add_of_sub (by positivity) hr))
  exact fieldMax_le (by positivity) (fun i hi => (ht i hi).trans
    (mul_le_mul_of_nonneg_left (fieldMax_mono _ Finset.subset_union_left) hd.le))

omit [DecidableEq ι] in
theorem fieldMax_sq_le_sum (M : Finset ι) (v : ι → ℝ) :
    fieldMax M v ^ 2 ≤ ∑ i ∈ M, v i ^ 2 := by
  classical
  rcases (fieldMax_nonneg M v).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨i,hi,he⟩ := fieldMax_attained h
  rw [he,sq_abs]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) hi

omit [DecidableEq ι] in
theorem stop_squares (hd : 0 ≤ δ)
    (ht : fieldMax T v ≤ 12*A^2*Real.sqrt δ * fieldMax M v) :
    ∑ i ∈ T, v i ^ 2 ≤ (144*T.card*A^4*δ) * ∑ i ∈ M, v i ^ 2 := by
  calc
    _ ≤ ∑ _i ∈ T, (12*A^2*Real.sqrt δ * fieldMax M v)^2 := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((le_fieldMax _ hi).trans ht) _
    _ = (144*T.card*A^4*δ) * (fieldMax M v)^2 := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_pow,mul_pow,Real.sq_sqrt hd]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (fieldMax_sq_le_sum M v) (by positivity)

end QuantumPercolation
