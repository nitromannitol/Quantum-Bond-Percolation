import QuantumPercolation.Probability.ConditionalWords

/-! The scale bounds in the strip lemma and tail corollary of Section 5. -/

namespace QuantumPercolation.FiniteLaw

/-- With the manuscript's mark rate and offer cap, the squared total
variation is bounded by `ρ⁻⁸ / (q (1-q))`. -/
theorem totalVariation_sq_strip {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ρ : ℕ) (hρ : 1 < ρ) (offer : Offer) (ell : Bool) (n : ℕ)
    (hcap : ∀ w, offerCount offer n w ≤ ρ ^ 44) :
    ((forcedWordLaw hq₀ hq₁ (show 0 ≤ ((ρ : ℝ) ^ 26)⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hρ) (by decide : 26 ≠ 0)))
      offer ell n).totalVariation (wordLaw (bernoulli q hq₀.le hq₁.le) n)) ^ 2 ≤
      ((ρ : ℝ) ^ 8)⁻¹ / (q * (1 - q)) := by
  refine (totalVariation_sq_forcedWordLaw_le hq₀ hq₁ _ _ offer ell n _ hcap).trans_eq ?_
  push_cast
  have hρ₀ : (ρ : ℝ) ≠ 0 := by exact_mod_cast (show ρ ≠ 0 by omega)
  have hq := (mul_pos hq₀ (sub_pos.mpr hq₁)).ne'
  field_simp [hρ₀, hq]

/-- The numerical loss in the one-strip comparison is bounded by `ρ⁻³`
once the scale dominates the fixed total-variation constant. -/
theorem strip_loss_le {ρ C : ℝ} (hρ : 1 ≤ ρ) (hsize : 1 + 2 * C ≤ ρ) :
    Real.exp (-(ρ ^ 16)) + 2 * C / ρ ^ 4 ≤ (ρ ^ 3)⁻¹ := by
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have h₁ : ρ ^ 4 ≤ Real.exp (ρ ^ 16) :=
    (pow_le_pow_right₀ hρ (by decide : 4 ≤ 16)).trans
      ((by linarith only [pow_nonneg hρpos.le 16] : ρ ^ 16 ≤ 2 * ρ ^ 16).trans Real.two_mul_le_exp)
  have hexp : Real.exp (-(ρ ^ 16)) ≤ 1 / ρ ^ 4 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (pow_pos hρpos _) h₁
  calc
    _ ≤ (1 + 2 * C) / ρ ^ 4 := by rw [add_div]; exact add_le_add_left hexp _
    _ ≤ ρ / ρ ^ 4 := div_le_div_of_nonneg_right hsize (pow_nonneg hρpos.le _)
    _ = _ := by field_simp

/-- The exact final probability loss in Corollary 5.2. The prefactor
`C` can be `χ * 200^d` and `m` can be `300*d²`. -/
theorem tail_scale_bound {ρ C volume : ℝ} {m : ℕ} (N : ℕ)
    (hρ : Real.exp (3 / 2) ≤ ρ) (hC : C ≤ ρ) (hm : m + 1 ≤ N)
    (hvolume : volume ≤ C * ρ ^ m) :
    volume * ((ρ ^ 3)⁻¹) ^ N ≤ Real.exp (-3 * (N : ℝ)) := by
  have hρpos := (Real.exp_pos _).trans_le hρ
  have h₁ : 1 ≤ ρ :=
    (Real.one_le_exp (by norm_num)).trans hρ
  have hvol : volume ≤ ρ ^ N := calc
    _ ≤ C * ρ ^ m := hvolume
    _ ≤ ρ * ρ ^ m := mul_le_mul_of_nonneg_right hC (pow_nonneg hρpos.le _)
    _ = ρ ^ (m + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ h₁ hm
  have hpower : ρ ^ N * ((ρ ^ 3)⁻¹) ^ N = (ρ ^ 2)⁻¹ ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hexp : (ρ ^ 2)⁻¹ ≤ Real.exp (-3) := by
    have hsq := pow_le_pow_left₀ (Real.exp_pos (3 / 2)).le hρ 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos 3) hsq
  calc
    _ ≤ ρ ^ N * ((ρ ^ 3)⁻¹) ^ N :=
      mul_le_mul_of_nonneg_right hvol (pow_nonneg (inv_nonneg.mpr (pow_nonneg hρpos.le _)) _)
    _ = (ρ ^ 2)⁻¹ ^ N := hpower
    _ ≤ (Real.exp (-3)) ^ N := pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hρpos.le _)) hexp _
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm]

/-- The residual dependence event is bounded by `exp(-3ρ¹⁵)` after
`ρ¹⁵` strips at contraction rate `ρ⁻³`. -/
theorem prob_tail_expose {H : ℕ → Type*} [∀ n, Fintype (H n)]
    (P : FiniteLaw (H 0)) (next : ∀ n, H n → FiniteLaw (H (n + 1)))
    (gap : ∀ n, H n → ℕ) (ρ : ℕ) {C volume : ℝ} {m : ℕ}
    (hρ : Real.exp (3 / 2) ≤ (ρ : ℝ)) (hC : C ≤ ρ) (hm : m + 1 ≤ ρ ^ 15)
    (hvolume : volume ≤ C * (ρ : ℝ) ^ m) (hinitial : ∀ a, (gap 0 a : ℝ) ≤ volume)
    (hstep : ∀ j < ρ ^ 15, ∀ a, (next j a).expect (fun b => (gap (j + 1) b : ℝ)) ≤
      (gap j a : ℝ) * (((ρ : ℝ) ^ 3)⁻¹)) :
    (expose P next (ρ ^ 15)).prob (fun a => 0 < gap (ρ ^ 15) a) ≤
      Real.exp (-3 * ((ρ ^ 15 : ℕ) : ℝ)) :=
  (prob_gap_expose P next gap (by positivity) _ hstep hinitial).trans
    (tail_scale_bound (ρ ^ 15) hρ hC hm hvolume)

end QuantumPercolation.FiniteLaw
