import QuantumPercolation.ScaleTest

/-! Uniform control of the total loss over every allowed deterministic chain. -/

namespace QuantumPercolation
open Filter
noncomputable section

def rateLoss (s : ℕ) := (s : ℝ) ^ (-(1/20) : ℝ)
def scaleRate (L : ℕ → ℕ) (m : ℝ) : ℕ → ℝ
  | 0 => m
  | n+1 => scaleRate L m n - rateLoss (L n)

theorem rateLoss_nonneg (s : ℕ) : 0 ≤ rateLoss s := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem rateLoss_step {s t α : ℕ} (hs : 2^20 ≤ s) (hα : 2 ≤ α) (ht : s^α ≤ t) :
    2 * rateLoss t ≤ rateLoss s := by
  have he : (2:ℝ)^20 * s ≤ (t : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right s hs).trans
      ((show s*s ≤ s^α by rw [← sq]; exact Nat.pow_le_pow_right (by omega) hα).trans ht)
  have hp : 0 < s := by omega
  have h := Real.rpow_le_rpow_of_nonpos (by positivity) he (by norm_num : -(1/20 : ℝ) ≤ 0)
  have htwo : ((2:ℝ)^20) ^ (-(1/20) : ℝ) = 1/2 := by
    rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  rw [Real.mul_rpow (by positivity) (by positivity),htwo] at h
  unfold rateLoss
  linarith

theorem scaleRate_control {L : ℕ → ℕ} {α : ℕ} (hα : 2 ≤ α)
    (hL : ∀ i, L i ^ α ≤ L (i+1)) (hs : 2^20 ≤ L 0) (m : ℝ) (n : ℕ) :
    2^20 ≤ L n ∧ m - 2 * rateLoss (L 0) + 2 * rateLoss (L n) ≤ scaleRate L m n ∧
      scaleRate L m n ≤ m := by
  induction n with
  | zero => exact ⟨hs,by simp [scaleRate],le_rfl⟩
  | succ n ih =>
    obtain ⟨hn,ha,hb⟩ := ih
    have hl : L n ≤ L (n+1) :=
      (Nat.le_self_pow (by omega : α ≠ 0) (L n)).trans (hL n)
    rw [scaleRate]
    exact ⟨hn.trans hl,by linarith [rateLoss_step hn hα (hL n)],
      by linarith [rateLoss_nonneg (L n)]⟩

theorem scaleRate_uniform {m : ℝ} (hm : 0 < m) {α : ℕ} (hα : 2 ≤ α) :
    ∀ᶠ s : ℕ in atTop, ∀ L : ℕ → ℕ, L 0 = s → (∀ i, L i ^ α ≤ L (i+1)) →
      ∀ n, m/2 ≤ scaleRate L m n ∧ scaleRate L m n ≤ m := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2^20),ht.eventually
    (gt_mem_nhds (by linarith : (0:ℝ) < m/4))] with s hs he
  intro L h0 hL n
  subst s
  change rateLoss (L 0) < m/4 at he
  obtain ⟨_,ha,hb⟩ := scaleRate_control hα hL hs m n
  exact ⟨by linarith [rateLoss_nonneg (L n)],hb⟩

end
end QuantumPercolation
