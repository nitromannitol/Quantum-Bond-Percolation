import QuantumPercolation.Finite.GlueScales
import QuantumPercolation.Finite.ParentLevels

/-! Scale arithmetic connecting the intermediate radius, the enlarged
frozen radius, and the parent gluing radius. -/

namespace QuantumPercolation.Finite

open Filter

theorem scalePower_eq_rho (h d : ℕ) :
    h ^ scalePower d = (h ^ (d + 1)) ^ (300 * d) := by
  rw [← pow_mul]
  congr 1
  unfold scalePower
  ring

/-- The intermediate count cutoff is contained in the newly frozen
closed balls at the parent scale. -/
theorem intermediate_radius_le_frozen_radius {d ρ L : ℕ}
    (hd : 2 ≤ d) (hρ : 2 ≤ ρ) (hL : ρ ^ (300 * d) ≤ L) :
    (1 : ℝ) + (ρ : ℝ) ^ 59 ≤ (L : ℝ) ^ (13 / 20 : ℝ) := by
  have hr : (1 : ℝ) ≤ ρ := by exact_mod_cast (show 1 ≤ ρ by omega)
  have hr₂ : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1 ≤ (ρ : ℝ) ^ 59 := one_le_pow₀ hr
  have hstep : (1 : ℝ) + (ρ : ℝ) ^ 59 ≤ (ρ : ℝ) ^ 60 := by
    calc
      _ ≤ 2 * (ρ : ℝ)^59 := by linarith
      _ ≤ (ρ : ℝ)^59 * ρ := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ (ρ : ℝ)^59 by positivity)
      _ = _ := by
        rw [show (60 : ℕ) = 59 + 1 by decide]
        rfl
  have hpow : ((ρ : ℝ) ^ (300 * d)) ^ (13 / 20 : ℝ) ≤
      (L : ℝ) ^ (13 / 20 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hL) (by norm_num)
  refine hstep.trans (le_trans ?_ hpow)
  rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hr
  push_cast
  linarith

/-- The exceptional count bound is at most the power used in the
gluing cost. -/
theorem exceptional_count_le_parent_pow {d ρ L k : ℕ}
    (hd : 2 ≤ d) (hρ : 1 ≤ ρ) (hL : ρ ^ (300 * d) ≤ L)
    (hk : k ≤ ρ ^ 16) : (k : ℝ) ≤ (L : ℝ) ^ (1 / 20 : ℝ) := by
  have hr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ (ρ : ℝ) ^ 16 := by exact_mod_cast hk
    _ ≤ ((ρ : ℝ) ^ (300 * d)) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hr
      push_cast
      linarith
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hL) (by norm_num)

/-- The integer cutoff is large enough for the enlarged frozen
projection diameter and all old neighborhoods used by LocalContraction. -/
theorem parent_cut_geometry {d h L D₀ : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hL : h ^ scalePower d ≤ L) (hD : (D₀ : ℝ) ≤ (L : ℝ) ^ (4 / 5 : ℝ)) :
    D₀ ≤ parentCutRadius L ∧ D₀ + 2*h ≤ 2*parentCutRadius L := by
  have hα : 2 ≤ scalePower d := by unfold scalePower; nlinarith
  have hpow : h ^ 2 ≤ L := (Nat.pow_le_pow_right (by omega) hα).trans hL
  have hL' : 1 ≤ L := (one_le_pow₀ hh).trans hpow
  have hbase : (1 : ℝ) ≤ L := by exact_mod_cast hL'
  have hsqrt : (h : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by exact_mod_cast hpow)
  have hrad : (h : ℝ) ≤ (L : ℝ) ^ (4 / 5 : ℝ) := hsqrt.trans (by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num))
  have hR := (parentCutRadius_bounds hL').1
  have hRD : (D₀ : ℝ) ≤ (parentCutRadius L : ℝ) := by linarith
  have hRh : (D₀ : ℝ) + 2*(h : ℝ) ≤ 2*(parentCutRadius L : ℝ) := by linarith
  exact ⟨by exact_mod_cast hRD, by exact_mod_cast hRh⟩

/-- The test failure estimate from the two levels is below the
numerical sampled bound in Lemma 6.1. -/
theorem two_gap_levels_failure_le_binary {ρ h : ℕ} (hh : 1 ≤ h) (hρ : h ≤ ρ) :
    2 * Real.exp (-(3 * (ρ : ℝ) ^ 15)) ≤ ((2 : ℝ) ^ (h ^ 2))⁻¹ := by
  have hr : (1 : ℝ) ≤ ρ := by exact_mod_cast (hh.trans hρ)
  have hh' : (h : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp : (h : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 15 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hh' _).trans
      (pow_le_pow_right₀ hr (by decide))
  have hp₁ : 1 ≤ (ρ : ℝ) ^ 15 := one_le_pow₀ hr
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    exact this
  have hpos : 0 < (2 : ℝ) := by norm_num
  rw [← Real.exp_log hpos, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (h : ℝ))]

/-- The two count-test failures consume at most half of the parent
error bound when the parent stretch exponent is at most 2ρ¹⁵. -/
theorem two_gap_levels_failure_le_half {ρ : ℕ} (hρ : 4 ≤ ρ)
    {s : ℝ} (hs : s ≤ 2 * (ρ : ℝ)^15) :
    2 * Real.exp (-(3 * (ρ : ℝ)^15)) ≤ Real.exp (-s) / 2 := by
  have hρ' : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp : (4 : ℝ) ≤ (ρ : ℝ)^15 := hρ'.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ ρ by linarith)
      (show 1 ≤ 15 by decide))
  have hlog : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    norm_num at this ⊢
    exact this
  have h : 4 * Real.exp (-(3 * (ρ : ℝ)^15)) ≤ Real.exp (-s) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_add, Real.exp_le_exp]
    linarith
  linarith

/-- The actual upper-edge target interval in Proposition 2.1 is positive and
satisfies the parent level selection's simple lower bound. -/
theorem one_le_of_mem_squaredWindow {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {z : ℝ} (hz : z ∈ squaredWindow d N) : 1 ≤ z := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hInv := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 5) hn)
  have hΓ : 16 ≤ gammaTop d := by unfold gammaTop; nlinarith
  exact (show (1 : ℝ) ≤ gammaTop d - ((N : ℝ)^5)⁻¹ by linarith).trans hz.1

/-- The upper-edge energy of the actual target window is at least
two, which makes all old-window test levels at least one. -/
theorem two_le_of_mem_squaredWindow {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {z : ℝ} (hz : z ∈ squaredWindow d N) : 2 ≤ z := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hInv := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 5) hn)
  have hΓ : 16 ≤ gammaTop d := by unfold gammaTop; nlinarith
  exact (show (2 : ℝ) ≤ gammaTop d - ((N : ℝ)^5)⁻¹ by linarith).trans hz.1

theorem one_le_of_mem_testWindow {h : ℕ} {z t : ℝ} (hz : 2 ≤ z)
    (ht : t ∈ testWindow h z) : 1 ≤ t := by
  have he : Real.exp (-Real.sqrt h) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  linarith [ht.1]


end QuantumPercolation.Finite
