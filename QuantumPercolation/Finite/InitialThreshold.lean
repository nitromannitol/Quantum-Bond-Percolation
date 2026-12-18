import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

/-! The initial window stays above the geometric-series base with an
inverse-square margin, uniformly over the allowed initial scales. -/

namespace QuantumPercolation.Finite

open Filter
open scoped Topology

private theorem tendsto_inv_pow_three_atTop :
    Tendsto (fun L : ℝ => (L ^ 3)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))

private theorem tendsto_sq_mul_exp_neg_sqrt :
    Tendsto (fun L : ℝ => L ^ 2 * Real.exp (-Real.sqrt L)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp Real.tendsto_sqrt_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  change Real.sqrt L ^ 4 * Real.exp (-Real.sqrt L) = _
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hL]

/-- The improvement of the geometric base by half the deterministic gap
leaves a quarter of the gap below the lower test energy. -/
theorem eventually_initial_threshold_ge (Γ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L in atTop, ∀ Lin : ℝ, L ≤ Lin →
      (Γ - c / (2 * L ^ 2)) + c / (4 * L ^ 2) ≤
        Γ - (Lin ^ 5)⁻¹ - Real.exp (-Real.sqrt L) := by
  have hpol : ∀ᶠ L : ℝ in atTop, (L ^ 3)⁻¹ < c / 8 :=
    tendsto_inv_pow_three_atTop.eventually (gt_mem_nhds (by positivity : 0 < c / 8))
  have htail : ∀ᶠ L : ℝ in atTop, L ^ 2 * Real.exp (-Real.sqrt L) < c / 8 :=
    tendsto_sq_mul_exp_neg_sqrt.eventually (gt_mem_nhds (by positivity : 0 < c / 8))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpol, htail] with L hL hpol htail
  intro Lin hLin
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hpow : (Lin ^ 5)⁻¹ ≤ (L ^ 5)⁻¹ :=
    inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hLin _)
  have hsum : L ^ 2 * ((Lin ^ 5)⁻¹ + Real.exp (-Real.sqrt L)) ≤ c / 4 := by
    have hp := mul_le_mul_of_nonneg_left hpow (sq_nonneg L)
    have heq : L ^ 2 * (L ^ 5)⁻¹ = (L ^ 3)⁻¹ := by field_simp
    rw [heq] at hp
    rw [mul_add]
    linarith
  have hden : (Lin ^ 5)⁻¹ + Real.exp (-Real.sqrt L) ≤ (c / 4) / L ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hpos)).mpr hsum
  have h₁ : (c / 4) / L ^ 2 = c / (4 * L ^ 2) := by ring
  have h₂ : c / (2 * L ^ 2) = 2 * (c / (4 * L ^ 2)) := by ring
  rw [h₁] at hden
  rw [h₂]
  linarith

end QuantumPercolation.Finite
