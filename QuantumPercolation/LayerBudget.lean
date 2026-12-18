import QuantumPercolation.ResponseScale

/-! One numerical bound controls the absorption, sign and rank conditions. -/

namespace QuantumPercolation
open Filter
noncomputable section

def localFactor (h : ℕ) := Real.exp (2*(h:ℝ)^beta)
def localError (mstar : ℝ) (h : ℕ) := Real.exp (-mstar*h/16)

theorem eventually_layer_budget (C a : ℝ) (hc : 0 ≤ C) {mstar : ℝ} (hm : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, 144 * (C*(h:ℝ)^a) * localFactor h ^ 4 *
      Real.sqrt (localError mstar h) < 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_rpow (144*C) a 1 (mstar/64)
    zero_lt_one (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    tendsto_natCast_atTop_atTop.eventually (eventually_rpow_dominate
      (by norm_num [beta] : beta < 1) (show 0 < mstar/512 by positivity))] with h he hd
  rw [Real.rpow_one] at hd
  change 144*C*(h:ℝ)^a * Real.exp (-(mstar/64)*(h:ℝ)^(1:ℝ)) < 1 at he
  rw [Real.rpow_one] at he
  rw [localFactor,localError,Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_nat_mul, mul_assoc _ (Real.exp _),
    ← Real.exp_add,← mul_assoc]
  refine lt_of_le_of_lt ?_ he
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  push_cast
  linarith

theorem layer_budget {A δ M k : ℝ} (ha : 1 ≤ A) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : 1 ≤ M) (hk : k ≤ M) (hb : 144*M*A^4*Real.sqrt δ < 1) :
    δ ≤ 1/2 ∧ 2*δ*A*(1+2*A) ≤ 1/2 ∧
      k*(Real.sqrt δ + 2*δ*A) < 1/(4*A) ∧
      12*A^2*Real.sqrt δ ≤ 1 ∧ 144*M*A^4*δ < 1 := by
  have ha₀ : 0 < A := by linarith
  have hm₀ : 0 < M := by linarith
  have hδ : δ ≤ Real.sqrt δ := by
    nlinarith [Real.sq_sqrt hd,Real.sqrt_nonneg δ,Real.sqrt_le_one.mpr hd']
  have h1 : A ≤ A^2 := by nlinarith
  have h2 : A^2 ≤ A^4 := by nlinarith [sq_nonneg (A^2-1)]
  have h3 : M*A^2*Real.sqrt δ ≤ M*A^4*Real.sqrt δ := by gcongr
  have h4 : A^2*Real.sqrt δ ≤ M*A^2*Real.sqrt δ := by
    rw [mul_assoc M]
    exact le_mul_of_one_le_left (by positivity) hm
  have h5 : δ*A ≤ A^2*Real.sqrt δ := by rw [mul_comm δ]; gcongr
  have h6 : δ*A^2 ≤ A^2*Real.sqrt δ := by rw [mul_comm δ]; gcongr
  have h7 : δ ≤ δ*A := le_mul_of_one_le_right hd ha
  refine ⟨by linarith,by linarith,?_,by linarith,?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hk
      (show 0 ≤ (Real.sqrt δ + 2*δ*A)*(4*A) by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left h5 hm₀.le,mul_le_mul_of_nonneg_left h6 hm₀.le,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ M*Real.sqrt δ by positivity),h3,hb,
      show 0 ≤ M*A^4*Real.sqrt δ by positivity]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hδ (by positivity)) hb

end
end QuantumPercolation
