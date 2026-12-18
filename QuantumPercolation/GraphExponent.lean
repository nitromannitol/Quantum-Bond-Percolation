import QuantumPercolation.RadiusMoment

/-! Explicit loss of rate when combining the lattice and detour radii. -/
namespace QuantumPercolation
variable {d : ℕ} {A c R : ℝ}

noncomputable def graphMomentRate (A c : ℝ) := min ((1/4)/(2*A)) (c/(2*(A+2)))

theorem graphMomentRate_pos (hA : 1 ≤ A) (hc : 0 < c) : 0 < graphMomentRate A c := by
  unfold graphMomentRate
  positivity

theorem graphExponent_le (hd : 0 < d) (hA : 1 ≤ A) (hc : 0 < c) (hr : 0 ≤ R)
    (M : ℕ) :
    Real.exp (graphMomentRate A c *
      (A*R + (A*((M:ℝ)+1) + ((2*M+1)^d:ℕ)))^stretch d) ≤
      Real.exp c * (Real.exp ((1/4:ℝ)*R^stretch d) + Real.exp (c*M)) := by
  let ν := stretch d
  have hp : 0 < ν := stretch_pos hd
  have hq : ν ≤ 1 := stretch_le_one hd
  have hA' : 0 < A := by linarith
  have hd' : 0 < (d:ℝ) := by positivity
  have hν : (d:ℝ)*ν ≤ 1 := by
    unfold ν stretch
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hm : (1:ℝ) ≤ 2*M+1 := by linarith
  have hpow : ((2*(M:ℝ)+1)^d)^ν ≤ 2*M+1 := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_self_of_one_le hm hν
  have hB : (A*((M:ℝ)+1)+(2*M+1)^d:ℝ)^ν ≤ (A+2)*(M+1) := by
    refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hp.le hq).trans ?_
    have h1 : (1:ℝ) ≤ A*(M+1) := one_le_mul_of_one_le_of_one_le hA (by simp)
    linarith [Real.rpow_le_self_of_one_le h1 hq]
  have hR : (A*R)^ν ≤ A*R^ν := by
    rw [Real.mul_rpow hA'.le hr]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hA hq) (by positivity)
  let k := graphMomentRate A c
  have hk : 0 < k := graphMomentRate_pos hA hc
  have hk1 : k * (2*A) ≤ 1/4 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hk2 : k * (2*(A+2)) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  push_cast
  have hb := (Real.rpow_add_le_add_rpow (mul_nonneg hA'.le hr)
    (show 0 ≤ A*((M:ℝ)+1)+(2*M+1)^d by positivity) hp.le hq).trans (add_le_add hR hB)
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hk.le)).trans ?_
  have h1 := mul_le_mul_of_nonneg_right hk1 (Real.rpow_nonneg hr ν)
  have h2 := mul_le_mul_of_nonneg_right hk2 (show (0:ℝ) ≤ M+1 by positivity)
  change _ ≤ Real.exp c * (Real.exp ((1/4:ℝ)*R^ν) + Real.exp (c*M))
  rcases le_total ((1/4:ℝ)*R^ν) (c*M) with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le)
      (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le)
      (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

end QuantumPercolation
