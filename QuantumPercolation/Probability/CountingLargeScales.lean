import QuantumPercolation.Probability.CountingReadiness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Large-scale comparisons for the initial and nonreadiness probabilities. -/

open Filter
open scoped Topology

namespace QuantumPercolation

/-- A fixed power prefactor is absorbed by a stretched exponential. -/
theorem tendsto_rpow_mul_exp_neg_rpow (C a η c : ℝ) (hη : 0 < η) (hc : 0 < c) :
    Tendsto (fun x : ℝ => C * x ^ a * Real.exp (-c * x ^ η)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / η) c hc).comp
    (tendsto_rpow_atTop hη)
  have h' := tendsto_const_nhds (x := C) |>.mul h
  simpa only [mul_zero] using h'.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change C * ((x ^ η) ^ (a / η) * Real.exp (-c * x ^ η)) = _
    rw [← Real.rpow_mul hx, show η * (a / η) = a by field_simp]
    ring)

/-- The power prefactor in the initial-scale estimate fits within the
larger stretched exponential rate once the scale is large. -/
theorem eventually_initial_error_le (C a β ν : ℝ) (hν : 0 < ν) (hβ : ν < β) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a * Real.exp (-(x ^ β)) ≤ Real.exp (-(x ^ ν)) := by
  have hdecay := (tendsto_rpow_mul_exp_neg_rpow C a β (1 / 2) (hν.trans hβ) (by norm_num))
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hratio := (tendsto_rpow_atTop (sub_pos.mpr hβ)).eventually_ge_atTop (2 : ℝ)
  filter_upwards [hdecay, hratio, eventually_gt_atTop (0 : ℝ)] with x hsmall hbig hx
  have hβν : 2 * x ^ ν ≤ x ^ β := calc
    _ ≤ x ^ (β - ν) * x ^ ν := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hsmall' : C * x ^ a * Real.exp (-(1 / 2) * x ^ β) ≤ 1 := hsmall.le
  calc
    _ = (C * x ^ a * Real.exp (-(1 / 2) * x ^ β)) * Real.exp (-(1 / 2) * x ^ β) := by
      rw [mul_assoc (C * x ^ a), ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1 * Real.exp (-(1 / 2) * x ^ β) := mul_le_mul_of_nonneg_right hsmall' (Real.exp_pos _).le
    _ ≤ Real.exp (-(x ^ ν)) := by rw [one_mul, Real.exp_le_exp]; linarith

/-- The nonreadiness bound after selecting N separated sites, with the
same factor one half as in equation (4.4). -/
theorem readiness_scale_bound {base scale : ℝ} {N : ℕ} (hbase₀ : 0 ≤ base)
    (hbase : base ≤ Real.exp (-4)) (hN : 0 < N) (hscale : scale ≤ 2 * (N : ℝ)) :
    base ^ N ≤ Real.exp (-scale) / 2 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hone : Real.exp (-(2 * (N : ℝ))) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 * (N : ℝ))])
  calc
    _ ≤ Real.exp (-4) ^ N := pow_le_pow_left₀ hbase₀ hbase _
    _ = Real.exp (-(2 * (N : ℝ))) * Real.exp (-(2 * (N : ℝ))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (-scale) * (1 / 2) :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hone (Real.exp_pos _).le
        (Real.exp_pos _).le
    _ = _ := by ring

end QuantumPercolation
