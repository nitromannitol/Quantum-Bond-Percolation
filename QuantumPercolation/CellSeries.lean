import QuantumPercolation.CellBoxes

/-! Polynomial volume growth and exponential summability on cell labels. -/

namespace QuantumPercolation
open Filter Set
variable {d : ℕ}

theorem summable_cell_exp (hd : 0 < d) (x : CellIndex d) {c : ℝ} (hc : 0 < c) :
    Summable fun y => Real.exp (-c * cellDist x y) := by
  let S (n : ℕ) := {y | cellDist x y = n}
  have hf (n : ℕ) : (S n).Finite := by
    apply (cellBall x (n+1)).finite_toSet.subset
    intro y hy
    exact (mem_cellBall (Nat.succ_pos n)).mpr ((show cellDist x y = n from hy).le.trans
      (Nat.le_succ _))
  letI (n : ℕ) : Fintype (S n) := (hf n).fintype
  have hp (y : CellIndex d) : ∃! n, y ∈ S n :=
    ⟨cellDist x y, rfl, fun _ h => Eq.symm h⟩
  apply (summable_partition (fun _ => (Real.exp_pos _).le) hp).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  refine ((Real.summable_pow_mul_exp_neg_nat_mul d hc).mul_left
    (((2^(d-1) * 3^d : ℕ) : ℝ))).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcard : Fintype.card (S n) ≤ 2^(d-1) * 3^d * n^d := by
    let e : S n → cellBall x n := fun y => ⟨y.val,(mem_cellBall hn).mpr
      (show cellDist x y.val = n from y.property).le⟩
    refine (Fintype.card_le_of_injective e (fun _ _ he => Subtype.ext (congrArg (fun z : cellBall x n => z.val) he))).trans ?_
    rw [Fintype.card_coe, card_cellBall _ _ hd hn, mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have he (y : S n) : cellDist x y.val = n := y.property
  rw [tsum_fintype]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le

end QuantumPercolation
