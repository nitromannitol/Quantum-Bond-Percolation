import QuantumPercolation.Statements

/-! Summability under stretched exponential tails and eventual exclusions. -/

namespace QuantumPercolation
open Filter MeasureTheory
open scoped Topology ENNReal

theorem summable_stretched (k : ℕ) {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    Summable fun n : ℕ => (n : ℝ)^k * Real.exp (-c * (n : ℝ)^ν) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((k+2 : ℕ) : ℝ)/ν) c hc).comp
    ((tendsto_rpow_atTop hν).comp tendsto_natCast_atTop_atTop)
  refine (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ),ht.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  simp only [Function.comp_apply] at he
  rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hν.ne', Real.rpow_natCast,
    pow_add] at he
  rw [Real.norm_of_nonneg (by positivity),le_div_iff₀ (by positivity),mul_right_comm]
  exact he.le

theorem ae_exclude_of_real_summable {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (A : ℕ → Set Ω) {f : ℕ → ℝ}
    (hs : Summable f) (h : ∀ᶠ n in atTop, P.real (A n) ≤ f n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  have hh : Summable fun n => P.real (A n) :=
    hs.of_norm_bounded_eventually_nat (h.mono fun n hn =>
      by rwa [Real.norm_of_nonneg measureReal_nonneg])
  apply ae_eventually_notMem
  have he := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg (μ := P) (s := A n)) hh
  simp only [ofReal_measureReal (measure_ne_top P _)] at he
  rw [← he]
  exact ENNReal.ofReal_ne_top

end QuantumPercolation
