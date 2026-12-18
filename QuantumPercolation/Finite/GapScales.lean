import QuantumPercolation.Finite.BlockSize
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The deterministic scale comparisons in the uniform gap argument. -/

namespace QuantumPercolation.Finite

/-- The radius after adjoining the old frozen components is below
ρ⁶⁰ when the new region has radius 1 + ρ⁵⁹. -/
theorem frozen_radius_lt_pow_sixty {ρ D : ℕ} (hρ : 4 ≤ ρ) (hD : D ≤ ρ) :
    1 + ρ ^ 59 + D + 2 < ρ ^ 60 := by
  have hpow : ρ ≤ ρ ^ 59 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < ρ by omega) (show 1 ≤ 59 by decide)
  have hmul := Nat.mul_le_mul_right (ρ ^ 59) hρ
  have hbound : 1 + ρ ^ 59 + D + 2 < 4 * ρ ^ 59 := by omega
  simpa only [← pow_succ'] using hbound.trans_le hmul

/-- The integer separation at block size ρ^(70d) + 1 exceeds four
times the width parameter exp(-ρ^(145d)), once ρ dominates the fixed
logarithmic constants. -/
theorem four_mul_exp_neg_lt_integer_spacing {ρ d : ℕ} {G : ℝ}
    (hρ : 1 ≤ ρ) (hd : 0 < d) (hG : 1 ≤ G)
    (hsize : 4 * Real.log G + Real.log 4 < (ρ : ℝ)) :
    4 * Real.exp (-((ρ : ℝ) ^ (145 * d))) <
      (G ^ ((ρ ^ (70 * d) + 1) ^ 2))⁻¹ := by
  have hr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hlarge : (4 * Real.log G + Real.log 4) < (ρ : ℝ) ^ (5 * d) := by
    apply hsize.trans_le
    simpa only [pow_one] using pow_le_pow_right₀ hr (show 1 ≤ 5 * d by omega)
  let N := (ρ ^ (70 * d) + 1) ^ 2
  have hN : (N : ℝ) ≤ 4 * (ρ : ℝ) ^ (140 * d) := by
    have hp : 1 ≤ (ρ : ℝ) ^ (70 * d) := one_le_pow₀ hr
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (ρ : ℝ) ^ (70 * d) + 1)
      (show (ρ : ℝ) ^ (70 * d) + 1 ≤ 2 * (ρ : ℝ) ^ (70 * d) by linarith) 2
    rw [mul_pow, ← pow_mul, show 70 * d * 2 = 140 * d by omega] at hsq
    exact_mod_cast hsq
  have hp : 1 ≤ (ρ : ℝ) ^ (140 * d) := one_le_pow₀ hr
  have hlg : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hb : Real.log 4 + (N : ℝ) * Real.log G < (ρ : ℝ) ^ (145 * d) := by
    calc
      _ ≤ (4 * Real.log G + Real.log 4) * (ρ : ℝ) ^ (140 * d) := by
        nlinarith [mul_le_mul_of_nonneg_right hN hlg, mul_le_mul_of_nonneg_left hp hl4]
      _ < (ρ : ℝ) ^ (5 * d) * (ρ : ℝ) ^ (140 * d) :=
        mul_lt_mul_of_pos_right hlarge (zero_lt_one.trans_le hp)
      _ = _ := by rw [← pow_add]; congr 1; omega
  change 4 * Real.exp (-((ρ : ℝ) ^ (145 * d))) < (G ^ N)⁻¹
  have hpow : G ^ N = Real.exp ((N : ℝ) * Real.log G) := by
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hG)]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_add, hpow, ← Real.exp_neg,
    Real.exp_lt_exp]
  linarith

/-- The spectral levels in the test window are unique if any two
distinct eigenvalues are farther apart than its width. -/
theorem eq_of_mem_Ioc_of_separation {lo hi u v s : ℝ}
    (hu : u ∈ Set.Ioc lo hi) (hv : v ∈ Set.Ioc lo hi)
    (hwidth : hi - lo ≤ s) (hsep : u ≠ v → s ≤ |u - v|) : u = v := by
  by_contra hne
  have h := hsep hne
  rw [abs_sub_comm] at h
  rw [le_abs] at h
  rcases h with h | h <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- Missing the entire half-open interval puts the complementary
eigenvalues strictly beyond the radius owned by the two test levels. -/
theorem lt_abs_sub_of_not_mem_Ioc {lo hi z t r : ℝ}
    (hlo : r < z - lo) (hhi : r < hi - z)
    (ht : t ∉ Set.Ioc lo hi) : r < |t - z| := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  rw [lt_abs]
  rcases ht with h | h
  · right
    linarith
  · left
    linarith

end QuantumPercolation.Finite
