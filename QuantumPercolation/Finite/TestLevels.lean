import QuantumPercolation.Finite.TestedGap
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Real.Sqrt

/-! Deterministic choice and scale bounds for the two transcendental
levels in the uniform gap argument. -/

namespace QuantumPercolation.Finite

/-- Each nonempty open interval contains a real number transcendental
over the rationals. -/
theorem exists_transcendental_Ioo {a b : ℝ} (h : a < b) :
    ∃ t ∈ Set.Ioo a b, Transcendental ℚ t := by
  have hd : Dense {x : ℝ | IsAlgebraic ℚ x}ᶜ :=
    Set.Countable.dense_compl ℝ (Algebraic.countable ℚ ℝ)
  obtain ⟨t, ht, hta⟩ := hd.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo (Set.nonempty_Ioo.mpr h)
  exact ⟨t, ht, hta⟩

/-- The two levels can be chosen from the target and scale alone. -/
theorem exists_transcendental_test_levels (z : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ lo hi : ℝ, Transcendental ℚ lo ∧ Transcendental ℚ hi ∧
      s < z - lo ∧ z - lo < 2 * s ∧ s < hi - z ∧ hi - z < 2 * s := by
  obtain ⟨lo, hlo, hloT⟩ := exists_transcendental_Ioo (a := z - 2 * s) (b := z - s) (by linarith)
  obtain ⟨hi, hhi, hhiT⟩ := exists_transcendental_Ioo (a := z + s) (b := z + 2 * s) (by linarith)
  exact ⟨lo, hi, hloT, hhiT, by linarith [hlo.2], by linarith [hlo.1],
    by linarith [hhi.1], by linarith [hhi.2]⟩

private theorem log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The small test levels lie inside the old-scale energy window. -/
theorem twice_test_radius_lt_old_window {ρ h d : ℕ} (hρ : 2 ≤ ρ)
    (hh : h ≤ ρ) (hd : 0 < d) :
    2 * Real.exp (-((ρ : ℝ) ^ (145 * d))) < Real.exp (-Real.sqrt h) := by
  have hr : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hs : Real.sqrt h ≤ (ρ : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hc : (h : ℝ) ≤ ρ := by exact_mod_cast hh
    exact hc.trans (by nlinarith)
  have hpow : (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ (145 * d) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 2 * (ρ : ℝ) ≤ (ρ : ℝ) ^ 2 := by nlinarith
  rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_add, Real.exp_lt_exp]
  linarith [log_two_lt_one]

/-- The test radius is larger than twice the next-scale spectral
resolution. -/
theorem twice_new_resolution_lt_test_radius {ρ L d : ℕ} (hρ : 2 ≤ ρ)
    (hL : ρ ^ (300 * d) ≤ L) (hd : 0 < d) :
    2 * Real.exp (-Real.sqrt L) < Real.exp (-((ρ : ℝ) ^ (145 * d))) := by
  have hr : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hroot : (ρ : ℝ) ^ (150 * d) ≤ Real.sqrt L := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, show 150 * d * 2 = 300 * d by omega]
    exact_mod_cast hL
  have hbase : 2 ≤ (ρ : ℝ) ^ (5 * d) := by
    refine hr.trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ ρ by linarith)
      (show 1 ≤ 5 * d by omega)
  have hm : 2 * (ρ : ℝ) ^ (145 * d) ≤ (ρ : ℝ) ^ (150 * d) := by
    rw [show 150 * d = 5 * d + 145 * d by omega, pow_add]
    exact mul_le_mul_of_nonneg_right hbase (by positivity)
  have h1 : 1 ≤ (ρ : ℝ) ^ (145 * d) := one_le_pow₀ (by linarith)
  rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_add, Real.exp_lt_exp]
  linarith [log_two_lt_one]

end QuantumPercolation.Finite
