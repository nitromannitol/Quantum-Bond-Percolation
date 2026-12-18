import QuantumPercolation.Finite.CompletionScale
import Mathlib.Algebra.Order.Floor.Semiring

/-! The integer radius of the closed newly frozen balls in the comparison after Lemma 6.1. -/

namespace QuantumPercolation.Finite

open Filter

/-- Rounding down the radius of the frozen ball still makes the
volume-weighted remote perturbation smaller than half the sampled
gap for all sufficiently large integer parent scales. -/
theorem eventually_remote_floor_residual_le_half_gap (d : ℕ) {C m : ℝ}
    (hC : 0 ≤ C) (hm : 0 < m) :
    ∀ᶠ L : ℕ in atTop, C * (L : ℝ) ^ d *
      Real.exp (-m * (⌊(L : ℝ) ^ (13 / 20 : ℝ)⌋₊ : ℝ)) ≤ Real.exp (-Real.sqrt L) / 2 := by
  let β : ℝ := 13 / 20
  have hβ : 0 < β := by norm_num [β]
  have hcast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop hβ).comp hcast
  have htail := hcast.eventually (eventually_remote_residual_le_half_gap d hC (c := m/2) (by positivity))
  filter_upwards [ht.eventually_ge_atTop (2 : ℝ), htail] with L hL htail
  change 2 ≤ (L : ℝ) ^ β at hL
  have hf : (L : ℝ) ^ β / 2 ≤ (⌊(L : ℝ) ^ β⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((L : ℝ) ^ β)]
  have he : Real.exp (-m * (⌊(L : ℝ) ^ β⌋₊ : ℝ)) ≤
      Real.exp (-(m / 2) * (L : ℝ) ^ β) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hf hm.le]
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg hC (by positivity))).trans htail

end QuantumPercolation.Finite
