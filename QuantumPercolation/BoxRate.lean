import QuantumPercolation.BoxSingleton

/-! Absorb the surface factor at the rate m/8, uniformly in the centers. -/

namespace QuantumPercolation
open Filter Set
open scoped Topology
noncomputable section

theorem absorb_surface (C : ℝ) (n : ℕ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ s : ℕ in atTop, C * (s : ℝ)^n * Real.exp (-m * s / 4) ≤
      Real.exp (-(m/8) * s) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (m/8)
    (by positivity)).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun s : ℕ => C * ((s : ℝ)^n * Real.exp (-(m/8) * s))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast,mul_zero] using h.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with s hs
  rw [show -m * (s : ℝ) / 4 = -(m/8) * s + -(m/8) * s by ring, Real.exp_add,
    ← mul_assoc, mul_assoc C]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hs.le

variable {d : ℕ}

def boxThreshold (m : ℝ) (s : ℕ) := Real.exp (-m * s / 4)

def surface (d s : ℕ) (m : ℝ) : ℝ :=
  ((2^(d-1) * (2*d) * s^(d-1) : ℕ) : ℝ) * (boxThreshold m s * gammaTop d)

theorem surface_nonneg (d s : ℕ) (m : ℝ) : 0 ≤ surface d s m := by
  unfold surface boxThreshold gammaTop
  positivity

theorem surface_eventually (d : ℕ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ s in atTop, surface d s m + surface d s m ≤ Real.exp (-(m/8) * s) := by
  filter_upwards [absorb_surface (2 * (2:ℝ)^(d-1) * (2*d) * gammaTop d) (d-1) hm] with s hs
  refine le_trans (le_of_eq ?_) hs
  unfold surface boxThreshold
  push_cast
  ring

theorem center_mem (x : CellIndex d) {s : ℕ} (hs : 0 < s) : x ∈ centerBox x s := by
  rw [mem_centerBox]
  intro i
  omega

def badBox (ω : Config d) (x : CellIndex d) (a b m : ℝ) (s : ℕ) : Set ℝ :=
  if hs : 0 < s then
    polynomialBad a b (boxPolynomial ω (centerBox x s) ⟨x,center_mem x hs⟩ (boxThreshold m s))
  else ∅

theorem centered_surface (hd : 0 < d) (x : CellIndex d) {s : ℕ} (hs : 2 ≤ s) (m : ℝ) :
    ((innerBoundary (centerBox x s)).card : ℝ) * (boxThreshold m s * gammaTop d) ≤
      surface d s m := by
  unfold surface
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_innerBoundary_cellBox _ hd hs))
    (by unfold boxThreshold gammaTop; positivity)

theorem centered_estimate (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ s : ℕ in atTop, ∀ (ω : Config d) (S : Resolution (cellOperator ω))
      (x y : CellIndex d) (a b : ℝ), s ≤ cellDist x y →
      Disjoint (badBox ω x a b m s) (badBox ω y a b m s) →
      S.envelope (Icc a b) x y ≤ Real.exp (-(m/8) * s) := by
  filter_upwards [eventually_ge_atTop 2, surface_eventually d hm] with s hs hsurf
  intro ω S x y a b hdist hbad
  have hp : 0 < s := by omega
  rw [badBox, badBox, dif_pos hp, dif_pos hp] at hbad
  exact (disjoint_box_estimate ω _ _ S _ _ (centerBox_disjoint x y hs hdist)
    (Real.exp_pos _).le hbad).trans ((add_le_add (centered_surface hd x hs m)
      (centered_surface hd y hs m)).trans hsurf)

end
end QuantumPercolation
