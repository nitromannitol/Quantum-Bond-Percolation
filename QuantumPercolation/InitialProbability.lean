import QuantumPercolation.InitialTest
import QuantumPercolation.InitialScales

/-! Uniform initial scale for all translates, sides, and energies. -/

namespace QuantumPercolation
open LatticeProb MeasureTheory Filter Set
noncomputable section

def initialRate (d : ℕ) (p : unitInterval) :=
  min (1/2 : ℝ) (-Real.log ((p : ℝ) / (starActivation d p : ℝ)) / 4)

theorem initialRate_bounds {d : ℕ} (hd : 0 < d) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    0 < initialRate d p ∧ initialRate d p < 1 ∧
    4 * initialRate d p ≤ -Real.log ((p : ℝ) / (starActivation d p : ℝ)) := by
  have hn := Real.log_neg (div_pos hp (starActivation_pos hd hp)) (starShape_ratio_lt_one hd hp hp')
  unfold initialRate
  exact ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num),
    by linarith [min_le_right (1/2 : ℝ) (-Real.log ((p : ℝ) / (starActivation d p : ℝ)) / 4)]⟩

def initialCost (d : ℕ) : ℝ := ((2 : ℝ)^(d-1) * 100^d)^2 * 40000

theorem initial_cost_le {d L s : ℕ} (hd : 0 < d) {base : Site d} (hs : s ≤ 100 * L)
    {r : ℝ} (hL : 0 < L) (hr : ((40000 : ℝ) * (L : ℝ)^2)⁻¹ ≤ r) :
    ((Finite.oddCellSet (cellBox base s)).card : ℝ)^2 * r⁻¹ ≤
      initialCost d * (L : ℝ)^(2*d+2) := by
  rw [Finite.card_oddCellSet,card_cellBox _ _ hd]
  have hi : r⁻¹ ≤ 40000 * (L : ℝ)^2 := by
    have hp : 0 < (40000 : ℝ) * (L : ℝ)^2 := by positivity
    exact (inv_le_comm₀ ((inv_pos.mpr hp).trans_le hr) hp).mpr hr
  have hx : (s : ℝ) ≤ 100 * L := by exact_mod_cast hs
  push_cast
  calc
    _ ≤ ((2:ℝ)^(d-1) * (100 * L : ℝ)^d)^2 * (40000 * (L : ℝ)^2) := by
      have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
      gcongr
    _ = _ := by
      unfold initialCost
      rw [pow_add, pow_mul, mul_pow]
      ring

end
end QuantumPercolation
