import QuantumPercolation.TestedCut
import QuantumPercolation.ScaleRates
import QuantumPercolation.Probability.CountingLargeScales

/-! The error budget in a child, uniformly in the energy and the rate. -/

namespace QuantumPercolation
open Filter

theorem eventually_rpow_dominate {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x^a ≤ c*x^b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (1/c)] with x hx hd
  rw [Real.rpow_sub hx,div_le_div_iff₀ hc (by positivity)] at hd
  linarith

theorem eventually_response_cost (d : ℕ) (Γ : ℝ) {p η : ℝ} (hp : 0 < p) (he : beta < η) :
    ∀ᶠ h : ℕ in atTop, ∀ m r : ℝ, m ≤ 1 →
      2*p*(h : ℝ)^η ≤ (m-r)*((h : ℝ)/8) →
      responseCost (2^(d-1)*h^d) Γ ((h:ℝ)^beta) m r (h/8) ≤ Real.exp (-p*(h:ℝ)^η) := by
  let C := (2:ℝ)^(d-1)*Γ^2*Real.exp 2
  have hlim := (tendsto_rpow_mul_exp_neg_rpow C d η (p/2)
    (lt_trans (by norm_num [beta]) he) (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one),
    tendsto_natCast_atTop_atTop.eventually (eventually_rpow_dominate he
      (show 0 < p/2 by positivity))] with h hsmall hle
  intro m r hm hr
  change C*(h:ℝ)^(d:ℝ)*Real.exp (-(p/2)*(h:ℝ)^η) < 1 at hsmall
  rw [Real.rpow_natCast] at hsmall
  unfold responseCost
  push_cast
  calc
    _ ≤ (2^(d-1)*(h:ℝ)^d)*Γ^2 * Real.exp (2 + -(p/2)*(h:ℝ)^η + -p*(h:ℝ)^η) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      linarith
    _ = (C*(h:ℝ)^d*Real.exp (-(p/2)*(h:ℝ)^η)) * Real.exp (-p*(h:ℝ)^η) := by
      rw [Real.exp_add,Real.exp_add]
      unfold C
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hsmall.le

theorem eventually_contraction_cost (d : ℕ) (Γ : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ m : ℝ, m ≤ 1 →
      responseCost (2^(d-1)*h^d) Γ ((h:ℝ)^beta) m (m-rateLoss h) (h/8) ≤ 1/2 := by
  have ht := (tendsto_rpow_mul_exp_neg_rpow 1 0 (19/20) (1/16) (by norm_num)
    (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_response_cost d Γ (p := 1/16) (η := 19/20) (by norm_num)
    (by norm_num [beta]),eventually_gt_atTop 0,ht.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/2))] with h hc hh he
  intro m hm
  refine (hc m _ hm ?_).trans ?_
  · rw [sub_sub_cancel,rateLoss, show (19/20:ℝ) = -(1/20) + 1 by norm_num,
      Real.rpow_add (by positivity : 0 < (h:ℝ)),Real.rpow_one]
    exact le_of_eq (by ring)
  · simpa using he.le

theorem eventually_field_cost (d : ℕ) (Γ : ℝ) {mstar : ℝ} (hmstar : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ m : ℝ, mstar ≤ m → m ≤ 1 →
      responseCost (2^(d-1)*h^d) Γ ((h:ℝ)^beta) m 0 (h/8) ≤ Real.exp (-mstar*h/16) := by
  filter_upwards [eventually_response_cost d Γ (p := mstar/16) (η := 1) (by positivity)
    (by norm_num [beta])] with h hc
  intro m h₀ hm
  simp only [Real.rpow_one] at hc
  refine (hc m 0 hm ?_).trans (le_of_eq (congrArg Real.exp (by ring)))
  nlinarith [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) h)]

theorem eventually_forcing_cost (d : ℕ) {Γ : ℝ} (hg : 0 < Γ) :
    ∀ᶠ h : ℕ in atTop,
      forcingCost (2^(d-1)*h^d) Γ ((h:ℝ)^beta) ≤ Real.exp (2*(h:ℝ)^beta)/(4*Γ) := by
  have hb : 0 < beta := by norm_num [beta]
  have h₀ := tendsto_rpow_mul_exp_neg_rpow (4*Γ) 0 beta 1 hb zero_lt_one
  have h₁ := tendsto_rpow_mul_exp_neg_rpow (4*Γ^2*2^(d-1)) d beta 1 hb zero_lt_one
  have ht := (h₀.add h₁).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0 < 1))] with h he
  let B := (h:ℝ)^beta
  have hsmall : 4*Γ*Real.exp (-B) + 4*Γ^2*2^(d-1)*(h:ℝ)^d*Real.exp (-B) < 1 := by
    simpa [B] using he
  have hl := mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos B).le
  rw [add_mul,mul_assoc _ (Real.exp (-B)),mul_assoc _ (Real.exp (-B)),
    ← Real.exp_add,neg_add_cancel,Real.exp_zero] at hl
  have he1 : 1 ≤ Real.exp B := Real.one_le_exp (by unfold B; positivity)
  rw [forcingCost,le_div_iff₀ (by positivity),two_mul,Real.exp_add]
  push_cast
  change (1 + Γ * _ * Real.exp B) * _ ≤ Real.exp B * Real.exp B
  nlinarith only [mul_le_mul_of_nonneg_right hl (Real.exp_pos B).le,
    mul_le_mul_of_nonneg_left he1 hg.le]

end QuantumPercolation
