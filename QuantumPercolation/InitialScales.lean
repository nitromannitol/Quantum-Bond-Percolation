import QuantumPercolation.Probability.CountingLargeScales
import QuantumPercolation.ScaleTest

/-! Uniform numerical comparisons on the entire initial range of side lengths. -/

namespace QuantumPercolation
open Filter
open scoped Topology

theorem initial_loss_small :
    ∀ᶠ L : ℕ in atTop, ((L : ℝ)^5)⁻¹ + Real.exp (-Real.sqrt L) ≤
      ((40000 : ℝ) * (L : ℝ)^2)⁻¹ := by
  have h₁ : Tendsto (fun x : ℝ => (x^3)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).inv_tendsto_atTop
  have h₂ : Tendsto (fun x : ℝ => x^2 * Real.exp (-Real.sqrt x)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using
      tendsto_rpow_mul_exp_neg_rpow 1 (↑(2 : ℕ)) (1/2) 1 (by norm_num) zero_lt_one
  have h := (h₁.add h₂).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, h.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1/40000))] with L hL hs
  have hp : 0 < (L : ℝ) := by positivity
  change ((L : ℝ)^3)⁻¹ + (L : ℝ)^2 * Real.exp (-Real.sqrt L) < 1/40000 at hs
  field_simp at hs ⊢
  linarith

theorem initial_margin {L N s : ℕ} (hL : 0 < L) (hLN : L ≤ N)
    (hLs : L ≤ s) (hs : s ≤ 100*L)
    (h : ((L : ℝ)^5)⁻¹ + Real.exp (-Real.sqrt L) ≤ ((40000 : ℝ) * (L : ℝ)^2)⁻¹) :
    ((40000 : ℝ) * (L : ℝ)^2)⁻¹ ≤
      ((s : ℝ)^2)⁻¹ / 2 - (((N : ℝ)^5)⁻¹ + Real.exp (-Real.sqrt L)) := by
  have h₁ : ((N : ℝ)^5)⁻¹ ≤ ((L : ℝ)^5)⁻¹ :=
    by gcongr
  have h₂ : ((100 * (L : ℝ))^2)⁻¹ ≤ ((s : ℝ)^2)⁻¹ := by
    have hs' : (s : ℝ) ≤ 100 * L := by exact_mod_cast hs
    have hp : 0 < s := hL.trans_le hLs
    gcongr
  have he : ((100 * (L : ℝ))^2)⁻¹ = 4 * ((40000 : ℝ) * (L : ℝ)^2)⁻¹ := by
    have hp : 0 < (L : ℝ) := by positivity
    field_simp
    ring
  linarith

end QuantumPercolation
