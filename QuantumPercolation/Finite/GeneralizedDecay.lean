import QuantumPercolation.Finite.GeneralizedPairs

/-! Polynomial growth is absorbed at the required cell decay rate m/64. -/
namespace QuantumPercolation.Finite
open Filter Set
noncomputable section
variable {d : ℕ}

/-- Polynomial growth measured from any one cell. -/
def CellPolynomialBounded (u : CellIndex d → ℂ) : Prop :=
  ∃ a : CellIndex d, ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧
    ∀ y, ‖u y‖ ≤ C * (1 + (cellDist a y : ℝ))^n

theorem CellPolynomialBounded.at_center {u : CellIndex d → ℂ}
    (hu : CellPolynomialBounded u) (x : CellIndex d) :
    ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧ ∀ y, ‖u y‖ ≤ C * (1 + (cellDist x y : ℝ))^n := by
  obtain ⟨a,C,n,hC,hp⟩ := hu
  refine ⟨C * (1+(cellDist a x:ℝ))^n,n,by positivity,fun y => (hp y).trans ?_⟩
  have htri : (cellDist a y : ℝ) ≤ (cellDist a x : ℝ) + (cellDist x y : ℝ) :=
    by exact_mod_cast cellDist_triangle a x y
  have hle : 1 + (cellDist a y : ℝ) ≤ (1+(cellDist a x:ℝ)) * (1+(cellDist x y:ℝ)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (cellDist a x) : (0:ℝ) ≤ _)
      (Nat.cast_nonneg (cellDist x y) : (0:ℝ) ≤ _)]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) hC.le

/-- Pointwise exponential decay of a nonzero polynomially bounded solution
from a nonzero anchor, once the distant bad sets are disjoint. -/
theorem generalized_decay_of_distant_good_pairs (hd : 0 < d) (ω : Config d)
    {m a b z : ℝ} (hm : 0 < m) (hz : z ∈ Icc a b) (ht : Transcendental ℚ z)
    {u : CellIndex d → ℂ} (hu : ∀ v, cellPointAction ω u v = (z : ℂ) * u v)
    (hpoly : CellPolynomialBounded u) (x : CellIndex d) (hx : u x ≠ 0)
    {R : ℕ} (hgood : ∀ y, R < cellDist x y →
      Disjoint (badBox ω x a b m (cellDist x y)) (badBox ω y a b m (cellDist x y))) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, ‖u y‖ ≤ C * Real.exp (-(m/64) * cellDist x y) := by
  obtain ⟨C,n,hC,hp⟩ := hpoly.at_center x
  have hx' : 0 < ‖u x‖ := norm_pos_iff.mpr hx
  let A := C^2 * (3:ℝ)^(2*n) / ‖u x‖
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((eventually_generalized_pair hd hm).and
    (absorb_surface A (2*n) (m := m/2) (half_pos hm)))
  let K := max (max R S) 1
  let B := max 1 (C * (1+(K:ℝ))^n * Real.exp ((m/64)*K))
  refine ⟨B, (zero_lt_one : (0:ℝ)<1).trans_le (le_max_left _ _),fun y => ?_⟩
  let s := cellDist x y
  change ‖u y‖ ≤ B * Real.exp (-(m/64) * s)
  by_cases hfar : K < s
  · have hS' : S ≤ s := by dsimp [K] at hfar; omega
    have hs : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by dsimp [K] at hfar; omega)
    have hR : R < s := by dsimp [K] at hfar; omega
    have hbound (v : CellIndex d) (hv : cellDist x v ≤ 2*s) :
        ‖u v‖ ≤ C * (3 * (s:ℝ))^n := by
      refine (hp v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC.le)
      have hvr : (cellDist x v:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast hv
      linarith
    obtain ⟨hpair, habsorb⟩ := hS s hS'
    have h := hpair ω x y a b z rfl (hgood y hR) hz ht u hu _ hbound
    rw [norm_mul] at h
    have hdec : ‖u y‖ ≤ A * (s:ℝ)^(2*n) * Real.exp (-(m/8)*s) := by
      apply (le_of_mul_le_mul_left ?_ hx')
      calc
        _ ≤ Real.exp (-(m/8)*s) * (C * (3*(s:ℝ))^n)^2 := h
        _ = ‖u x‖ * (A * (s:ℝ)^(2*n) * Real.exp (-(m/8)*s)) := by
          unfold A
          rw [mul_pow, ← pow_mul, mul_pow, pow_mul]
          field_simp
          ring
    have hmarg : A * (s:ℝ)^(2*n) * Real.exp (-(m/8)*s) ≤ Real.exp (-(m/16)*s) := by
      simpa only [show -(m/2) * (s:ℝ) / 4 = -(m/8)*s by ring,
        show -(m/2/8) = -(m/16) by ring] using habsorb
    refine hdec.trans (hmarg.trans ?_)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith : -(m/16) ≤ -(m/64)) (Nat.cast_nonneg s))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · have hle : (s:ℝ) ≤ K := by exact_mod_cast (le_of_not_gt hfar)
    have hsmall : ‖u y‖ ≤ C * (1+(K:ℝ))^n := by
      exact (hp y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le)
    refine hsmall.trans ?_
    calc
      _ = (C * (1+(K:ℝ))^n * Real.exp ((m/64)*K)) * Real.exp (-(m/64)*K) := by
        rw [mul_assoc, ← Real.exp_add, show (m/64)*(K:ℝ) + -(m/64)*K = 0 by ring,
          Real.exp_zero,mul_one]
      _ ≤ B * Real.exp (-(m/64)*s) :=
        mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
          (Real.exp_pos _).le (by dsimp [B]; positivity)

end
end QuantumPercolation.Finite
