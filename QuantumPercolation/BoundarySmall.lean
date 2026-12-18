import QuantumPercolation.BoxRate
import QuantumPercolation.ActualContraction

/-! The strict norm test follows from the distant entry bounds, uniformly in the center. -/
namespace QuantumPercolation
open Filter
variable {d : ℕ}

theorem eventually_boundary_small (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ s : ℕ in atTop, ∀ x : CellIndex d, ∀ g : innerBoundary (centerBox x s) → ℝ,
      (∀ j, |g j| ≤ Real.exp ((s : ℝ)^beta - m * cellDist j.val x)) →
      ∑ j, g j ^ 2 < boxThreshold m s ^ 2 := by
  filter_upwards [eventually_ge_atTop 24,absorb_surface (2^(d-1)) d
    (show 0 < 2*m/3 by positivity),tendsto_natCast_atTop_atTop.eventually
    (eventually_rpow_dominate (by norm_num [beta] : beta < 1)
      (show 0 < m/12 by positivity))] with s hs hab hpow
  intro x g hg
  rw [Real.rpow_one] at hpow
  have hh : (24:ℝ) ≤ s := by exact_mod_cast hs
  have hj (j : innerBoundary (centerBox x s)) :
      g j ^ 2 ≤ Real.exp (-m*(s:ℝ)/3) ^ 2 := by
    rw [← sq_abs]
    have h := center_boundary_distance j.property
    rw [cellDist_comm] at h
    have he : (s:ℝ) ≤ 2*(cellDist j.val x:ℝ)+2 := by exact_mod_cast h
    have hle : |g j| ≤ Real.exp (-m*s/3) :=
      (hg j).trans (Real.exp_le_exp.mpr (by nlinarith))
    gcongr
  have hc : Fintype.card (innerBoundary (centerBox x s)) ≤ 2^(d-1)*s^d := by
    rw [Fintype.card_coe,← card_cellBox (fun i => x.1 i - (s:ℤ)/2) s hd]
    exact Finset.card_le_card fun j hj => ((mem_innerBoundary _ _).mp hj).1
  have hc' : (Fintype.card (innerBoundary (centerBox x s)) : ℝ) ≤ 2^(d-1)*(s:ℝ)^d :=
    by exact_mod_cast hc
  refine lt_of_le_of_lt (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : Real.exp (-m*(s:ℝ)/3)^2 =
      Real.exp (-(2*m/3)*s/4) * boxThreshold m s ^ 2 := by
    rw [boxThreshold, sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he,← mul_assoc]
  have hlt : Real.exp (-(2*m/3/8)*s) < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) (by linarith))
  exact mul_lt_of_lt_one_left (by unfold boxThreshold; positivity)
    (((mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le).trans hab).trans_lt hlt)

end QuantumPercolation
