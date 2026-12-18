import QuantumPercolation.Finite.CompletionScale
import Mathlib.Algebra.Order.Floor.Semiring

/-! Numerical inequalities for the final parent gluing estimate. -/

namespace QuantumPercolation.Finite

open Filter

/-- An integer cutoff radius safely larger than the diameter bound. -/
noncomputable def parentCutRadius (L : ℕ) : ℕ :=
  2 * ⌈(L : ℝ) ^ (4 / 5 : ℝ)⌉₊

theorem parentCutRadius_bounds {L : ℕ} (hL : 1 ≤ L) :
    2 * (L : ℝ) ^ (4 / 5 : ℝ) ≤ (parentCutRadius L : ℝ) ∧
      (parentCutRadius L : ℝ) ≤ 4 * (L : ℝ) ^ (4 / 5 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hp : (1 : ℝ) ≤ (L : ℝ) ^ (4 / 5 : ℝ) :=
    Real.one_le_rpow h1 (by norm_num)
  have hceil := Nat.le_ceil ((L : ℝ) ^ (4 / 5 : ℝ))
  have hceil' := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg L) (4 / 5 : ℝ))
  simp only [parentCutRadius, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨by linarith, by linarith⟩

/-- The additive cost of the weighted maximum construction is
eventually below the next-scale exponent (L^{9/10}). -/
theorem eventually_glue_cost_le :
    ∀ᶠ L : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ (L : ℝ) ^ (1 / 20 : ℝ) →
      2 * ((k : ℝ) + 1) * (parentCutRadius L : ℝ) + Real.sqrt L ≤
        (L : ℝ) ^ (9 / 10 : ℝ) := by
  have hcast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hcast
  filter_upwards [eventually_ge_atTop (1 : ℕ), hpow.eventually_ge_atTop (17 : ℝ)] with L hL hpow
  intro k hk
  change 17 ≤ (L : ℝ) ^ (1 / 20 : ℝ) at hpow
  have hbase : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hR := (parentCutRadius_bounds hL).2
  have hK : (k : ℝ) + 1 ≤ 2 * (L : ℝ) ^ (1 / 20 : ℝ) := by linarith
  have hrad : (L : ℝ) ^ (1 / 20 : ℝ) * (L : ℝ) ^ (4 / 5 : ℝ) =
      (L : ℝ) ^ (17 / 20 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have hsqrt : Real.sqrt L ≤ (L : ℝ) ^ (17 / 20 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  calc
    _ ≤ 2 * (2 * (L : ℝ) ^ (1 / 20 : ℝ)) * (4 * (L : ℝ) ^ (4 / 5 : ℝ)) +
        Real.sqrt L := by
      apply add_le_add _ le_rfl
      apply mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num)) hR <;> positivity
    _ = 16 * ((L : ℝ) ^ (1 / 20 : ℝ) * (L : ℝ) ^ (4 / 5 : ℝ)) + Real.sqrt L := by ring
    _ ≤ 17 * (L : ℝ) ^ (17 / 20 : ℝ) := by rw [hrad]; linarith
    _ ≤ (L : ℝ) ^ (1 / 20 : ℝ) * (L : ℝ) ^ (17 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

/-- The exceptional-site bound in the manuscript is smaller than the
uniform exponent used by the preceding cost estimate. -/
theorem exceptionally_many_le_scale_pow {d L k : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (hk : (k : ℝ) ≤ (L : ℝ) ^ (16 / (300 * (d : ℝ)))) :
    (k : ℝ) ≤ (L : ℝ) ^ (1 / 20 : ℝ) := by
  have hbase : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  apply hk.trans
  apply Real.rpow_le_rpow_of_exponent_le hbase
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The commutator contraction coefficient is eventually strictly less
than one, with a uniform positive lower bound on the rate and a
polynomial bound on the parent cardinality. -/
theorem eventually_glue_commutator_lt_one (d : ℕ) {C Γ mstar : ℝ}
    (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) (hmstar : 0 < mstar) :
    ∀ᶠ L : ℕ in atTop, ∀ (N : ℕ) (m : ℝ),
      (N : ℝ) ≤ C * (L : ℝ) ^ d → mstar ≤ m →
      Real.exp (Real.sqrt L) * Real.sqrt N * Γ *
        Real.exp (-m * ((parentCutRadius L : ℝ) - 1)) < 1 := by
  have hcast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have htail := hcast.eventually
    (eventually_remote_residual_le_half_gap d (C := Γ*C) (c := mstar)
      (mul_nonneg hΓ hC) hmstar)
  filter_upwards [eventually_ge_atTop (1 : ℕ), htail] with L hL htail
  intro N m hN hm
  have hbase : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hR := (parentCutRadius_bounds hL).1
  have hp : (1 : ℝ) ≤ (L : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow hbase (by norm_num)
  have hp' : (L : ℝ) ^ (13 / 20 : ℝ) ≤ (L : ℝ) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  have hr : (L : ℝ) ^ (13 / 20 : ℝ) ≤ (parentCutRadius L : ℝ) - 1 := by linarith
  have hsqrt : Real.sqrt N ≤ (N : ℝ) := by
    by_cases hn : N = 0
    · simp [hn]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    nlinarith
  have he : Real.exp (-m * ((parentCutRadius L : ℝ) - 1)) ≤
      Real.exp (-mstar * (L : ℝ) ^ (13 / 20 : ℝ)) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ m by linarith),
      mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg L) (13 / 20 : ℝ))]
  have hprod : Real.sqrt N * Γ * Real.exp (-m * ((parentCutRadius L : ℝ) - 1)) ≤
      Γ * C * (L : ℝ) ^ d * Real.exp (-mstar * (L : ℝ) ^ (13 / 20 : ℝ)) := by
    calc
      _ ≤ (C * (L : ℝ) ^ d) * Γ * Real.exp (-mstar * (L : ℝ) ^ (13 / 20 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hsqrt.trans hN) hΓ) he (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ = Real.exp (Real.sqrt L) * (Real.sqrt N * Γ *
          Real.exp (-m * ((parentCutRadius L : ℝ) - 1))) := by ring
    _ ≤ Real.exp (Real.sqrt L) * (Real.exp (-Real.sqrt L) / 2) :=
      mul_le_mul_of_nonneg_left (hprod.trans htail) (Real.exp_pos _).le
    _ = 1 / 2 := by rw [← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ < _ := by norm_num

end QuantumPercolation.Finite
