import QuantumPercolation.LatticeEnvelope
import QuantumPercolation.ShellSeries

/-! A finite maximum of cell radii yields the lattice stretched moment. -/
namespace QuantumPercolation
open LatticeProb MeasureTheory
variable {d : ℕ}

theorem stretch_le_one (hd : 0 < d) : stretch d ≤ 1 := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold stretch
  exact div_le_one_of_le₀ (by linarith) (by positivity)

theorem measurable_sup_radius (S : Finset (CellIndex d)) {R : CellIndex d → Config d → ℕ}
    (hm : ∀ i, Measurable (R i)) :
    Measurable (fun ω => S.sup fun i => R i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    simp only [Finset.sup_insert]
    exact (hm i).sup ih

theorem radius_exp_le (hd : 0 < d) (S : Finset (CellIndex d)) (R : CellIndex d → ℕ) :
    Real.exp ((1/4:ℝ)*((3 + 2*S.sup R : ℕ):ℝ)^stretch d) ≤
      Real.exp 1 * (1 + ∑ i ∈ S, Real.exp ((1/2:ℝ)*(R i:ℝ)^stretch d)) := by
  have hp := stretch_pos hd
  have hq := stretch_le_one hd
  let r := ((S.sup R : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb := Real.rpow_add_le_add_rpow (by norm_num : (0:ℝ) ≤ 3)
    (show 0 ≤ 2*r by positivity) hp.le hq
  rw [Real.mul_rpow (by norm_num) hr] at hb
  have he : (1/4:ℝ)*(3+2*r)^stretch d ≤ 1 + 1/2*r^stretch d := by
    nlinarith [Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 3) hq,
      mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
        (by norm_num : (1:ℝ) ≤ 2) hq) (Real.rpow_nonneg hr (stretch d))]
  push_cast
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases S.eq_empty_or_nonempty with h | h
  · subst S
    simp [r,Real.zero_rpow hp.ne']
  obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup S h R
  unfold r
  rw [heq]
  exact (Finset.single_le_sum (f := fun i => Real.exp ((1/2:ℝ)*(R i:ℝ)^stretch d))
    (fun _ _ => (Real.exp_pos _).le) hi).trans (le_add_of_nonneg_left zero_le_one)

end QuantumPercolation
