import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! At the comparison scale the frozen radius beats the inverse-gap
scale, even after the volume factor. -/

namespace QuantumPercolation.Finite

open Filter
open scoped Topology

/-- The volume-weighted remote residual in the comparison after Lemma 6.1 is eventually below
half of the sampled inverse-gap threshold. -/
theorem eventually_remote_residual_le_half_gap (d : ℕ) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, C * L ^ d * Real.exp (-c * L ^ (13 / 20 : ℝ)) ≤
      Real.exp (-Real.sqrt L) / 2 := by
  let β : ℝ := 13 / 20
  let ε : ℝ := 3 / 20
  have hβ : 0 < β := by norm_num [β]
  have hε : 0 < ε := by norm_num [ε]
  have hLβ : Tendsto (fun L : ℝ => L ^ β) atTop atTop := tendsto_rpow_atTop hβ
  have hLε : Tendsto (fun L : ℝ => L ^ ε) atTop atTop := tendsto_rpow_atTop hε
  have htail := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / β)
    (c / 2) (by positivity)).comp hLβ).const_mul C
  have hsmall : ∀ᶠ L : ℝ in atTop, C * (L ^ β) ^ ((d : ℝ) / β) *
      Real.exp (-(c / 2) * L ^ β) < 1 / 2 := by
    simpa only [Function.comp_def, mul_assoc] using
      htail.eventually (gt_mem_nhds (by simp : C * 0 < 1 / 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLε.eventually_ge_atTop (2 / c), hsmall] with L hL he hs
  have hdeg : (L ^ β) ^ ((d : ℝ) / β) = L ^ d := by
    rw [← Real.rpow_mul hL.le, show β * ((d : ℝ) / β) = d by dsimp [β]; ring, Real.rpow_natCast]
  rw [hdeg] at hs
  have hrad : L ^ β = Real.sqrt L * L ^ ε := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL]
    norm_num [β, ε]
  have hmul : 1 ≤ c / 2 * L ^ ε := by
    have hh := (div_le_iff₀ hc).mp he
    linarith
  have hsqrt : Real.sqrt L ≤ (c / 2) * L ^ β := by
    rw [hrad, mul_left_comm]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hmul
  have hexp : Real.exp (-c * L ^ β) ≤
      Real.exp (-(c / 2) * L ^ β) * Real.exp (-Real.sqrt L) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  change C * L ^ d * Real.exp (-c * L ^ β) ≤ _
  calc
    _ ≤ C * L ^ d * (Real.exp (-(c / 2) * L ^ β) * Real.exp (-Real.sqrt L)) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (pow_nonneg hL.le _))
    _ = (C * L ^ d * Real.exp (-(c / 2) * L ^ β)) * Real.exp (-Real.sqrt L) := by ring
    _ ≤ (1 / 2) * Real.exp (-Real.sqrt L) :=
      mul_le_mul_of_nonneg_right hs.le (Real.exp_pos _).le
    _ = _ := by ring

end QuantumPercolation.Finite
