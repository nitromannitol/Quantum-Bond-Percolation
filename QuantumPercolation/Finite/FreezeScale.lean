import QuantumPercolation.Finite.ParentScaleArithmetic

/-! Large-scale numerical hypotheses for the actual freezing
component diameter lemma. -/

namespace QuantumPercolation.Finite

open Filter

/-- The selected-center count and rounded freezing radii give the
required diameter and center-packing hypotheses for Sections 4.2 to 4.4. -/
theorem eventually_frozen_diameter_arithmetic (d : ℕ) (hd : 2 ≤ d) :
    ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, h ^ scalePower d ≤ L →
      let ρ := h ^ (d+1)
      let B := ρ ^ 16
      let r := ⌊(L : ℝ) ^ (13 / 20 : ℝ)⌋₊
      let D := ⌊(h : ℝ) ^ (4 / 5 : ℝ)⌋₊
      B * (2*r + D + 4) ≤ L ∧
      (B+2) * (2*r + D + 4) ≤ ⌊(L : ℝ) ^ (4 / 5 : ℝ)⌋₊ := by
  have hcast : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp hcast
  filter_upwards [eventually_ge_atTop (1 : ℕ), hpow.eventually_ge_atTop (21 : ℝ)] with h hh hbig
  intro L hL
  dsimp only
  let ρ := h ^ (d+1)
  let B := ρ ^ 16
  let r := ⌊(L : ℝ) ^ (13 / 20 : ℝ)⌋₊
  let D := ⌊(h : ℝ) ^ (4 / 5 : ℝ)⌋₊
  have hα : 2 ≤ scalePower d := by unfold scalePower; nlinarith
  have hL₂ : h^2 ≤ L := (Nat.pow_le_pow_right (by omega) hα).trans hL
  have hL₁ : 1 ≤ L := (one_le_pow₀ hh).trans hL₂
  have hhL := (Nat.le_self_pow (by omega : (2 : ℕ) ≠ 0) h).trans hL₂
  have hbase : (1 : ℝ) ≤ L := by exact_mod_cast hL₁
  have hhbase : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hρL : ρ^(300*d) ≤ L := by
    change (h ^ (d+1)) ^ (300*d) ≤ L
    rw [← scalePower_eq_rho]
    exact hL
  have hB : (B : ℝ) ≤ (L : ℝ) ^ (1 / 20 : ℝ) :=
    exceptional_count_le_parent_pow hd (one_le_pow₀ hh) hρL le_rfl
  have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hbase (by norm_num)
  have hr1 : (1 : ℝ) ≤ (L : ℝ) ^ (13 / 20 : ℝ) := Real.one_le_rpow hbase (by norm_num)
  have hr : (r : ℝ) ≤ (L : ℝ) ^ (13 / 20 : ℝ) := Nat.floor_le (by positivity)
  have hD : (D : ℝ) ≤ (L : ℝ) ^ (13 / 20 : ℝ) := by
    calc
      _ ≤ (h : ℝ) ^ (4 / 5 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (h : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hhbase
          (by norm_num : (4 / 5 : ℝ) ≤ 1)
      _ ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by exact_mod_cast hL₂)
      _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  change 21 ≤ (h : ℝ) ^ (1 / 10 : ℝ) at hbig
  have hbigL : (21 : ℝ) ≤ (L : ℝ) ^ (1 / 10 : ℝ) := hbig.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg h) (show (h : ℝ) ≤ L by exact_mod_cast hhL) (by norm_num))
  have hprod : (((B+2)*(2*r+D+4) : ℕ) : ℝ) ≤ (L : ℝ) ^ (4 / 5 : ℝ) := by
    push_cast
    have hB' : (B : ℝ) + 2 ≤ 3 * (L : ℝ) ^ (1/20 : ℝ) := by linarith
    have hr' : 2*(r : ℝ) + D + 4 ≤ 7 * (L : ℝ) ^ (13/20 : ℝ) := by linarith
    calc
      _ ≤ 3 * (L : ℝ) ^ (1/20 : ℝ) * (7 * (L : ℝ) ^ (13/20 : ℝ)) :=
        mul_le_mul hB' hr' (by positivity) (by positivity)
      _ = 21 * ((L : ℝ) ^ (1/20 : ℝ) * (L : ℝ) ^ (13/20 : ℝ)) := by ring
      _ = 21 * (L : ℝ) ^ (7/10 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      _ ≤ (L : ℝ) ^ (1/10 : ℝ) * (L : ℝ) ^ (7/10 : ℝ) :=
        mul_le_mul_of_nonneg_right hbigL (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num
  have hDmax : (B+2)*(2*r+D+4) ≤ ⌊(L : ℝ) ^ (4 / 5 : ℝ)⌋₊ := Nat.le_floor hprod
  have hfloorL : ⌊(L : ℝ) ^ (4 / 5 : ℝ)⌋₊ ≤ L := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (4/5 : ℝ) ≤ 1))
  exact ⟨(Nat.mul_le_mul_right _ (Nat.le_add_right B 2)).trans (hDmax.trans hfloorL), hDmax⟩

end QuantumPercolation.Finite
