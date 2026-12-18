import QuantumPercolation.Finite.TestLevels
import QuantumPercolation.ScaleTest

/-! Deterministic test levels with all numerical conditions of the
parent gap argument. -/

namespace QuantumPercolation.Finite

/-- The two transcendental levels depend solely on the target and
scales. They lie in the old test interval, satisfy integer separation
at the intermediate block size, and surround the larger-than-needed
next-scale complementary gap. -/
theorem exists_parent_gap_levels {d ρ h L : ℕ} {z : ℝ}
    (hd : 2 ≤ d) (hρ : 4 ≤ ρ) (hh : h ≤ ρ)
    (hL : ρ ^ (300 * d) ≤ L)
    (hz : 2 * Real.exp (-((ρ : ℝ) ^ (145 * d))) ≤ z)
    (hlog : 4 * Real.log (2 * (2 * (d : ℝ)) ^ 2) + Real.log 4 < ρ) :
    ∃ lo hi : ℝ, Transcendental ℚ lo ∧ Transcendental ℚ hi ∧
      lo ∈ testWindow h z ∧ hi ∈ testWindow h z ∧ 0 ≤ lo ∧
      hi - lo ≤ ((2 * (2 * (d : ℝ)) ^ 2) ^ ((ρ ^ (70 * d) + 1) ^ 2))⁻¹ ∧
      2 * Real.exp (-Real.sqrt L) < z - lo ∧
      2 * Real.exp (-Real.sqrt L) < hi - z := by
  let s := Real.exp (-((ρ : ℝ) ^ (145 * d)))
  obtain ⟨lo, hi, hloT, hhiT, hlo, hlo', hhi, hhi'⟩ :=
    exists_transcendental_test_levels z (Real.exp_pos (-((ρ : ℝ) ^ (145 * d))))
  have hs : 0 < s := Real.exp_pos _
  have hb : 2 * s < Real.exp (-Real.sqrt h) :=
    twice_test_radius_lt_old_window (by omega) hh (by omega : 0 < d)
  have hnew : 2 * Real.exp (-Real.sqrt L) < s :=
    twice_new_resolution_lt_test_radius (by omega) hL (by omega : 0 < d)
  have hΓ : 1 ≤ 2 * (2 * (d : ℝ)) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hspacing := four_mul_exp_neg_lt_integer_spacing (G := 2 * (2 * (d : ℝ)) ^ 2)
    (show 1 ≤ ρ by omega) (show 0 < d by omega) hΓ hlog
  change s < z - lo at hlo
  change z - lo < 2 * s at hlo'
  change s < hi - z at hhi
  change hi - z < 2 * s at hhi'
  change 2 * s ≤ z at hz
  change 4 * s < _ at hspacing
  refine ⟨lo, hi, hloT, hhiT, ?_, ?_, by linarith, by linarith, hnew.trans hlo, hnew.trans hhi⟩
  · change z - Real.exp (-Real.sqrt h) ≤ lo ∧ lo ≤ z + Real.exp (-Real.sqrt h)
    constructor <;> linarith
  · change z - Real.exp (-Real.sqrt h) ≤ hi ∧ hi ≤ z + Real.exp (-Real.sqrt h)
    constructor <;> linarith

end QuantumPercolation.Finite
