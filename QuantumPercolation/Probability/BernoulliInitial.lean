import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Geometric-mean improvement, summation, and the initial-scale event bound. -/

open MeasureTheory

namespace QuantumPercolation

/-- Combine the annealed walk bound with the deterministic norm gap.
The arithmetic mean of the two matrix bounds gives `Γ-gap/2`. -/
theorem expected_power_geometric_mean {u Γ gap σ m : ℝ} (hu : 0 ≤ u)
    (hgap : 0 ≤ Γ - gap) (hΓ : 0 ≤ Γ) (hσ : 0 < σ)
    (hm : 4 * m ≤ -Real.log σ) (n r : ℕ)
    (hwalk : u ≤ Γ ^ n * σ ^ r) (hnorm : u ≤ (Γ - gap) ^ n) :
    u ≤ Real.exp (-2 * m * (r : ℝ)) * (Γ - gap / 2) ^ n := by
  have hmean : 0 ≤ Γ - gap / 2 := by linarith
  have hdecay : σ ≤ Real.exp (-4 * m) := by
    rw [← Real.exp_log hσ, Real.exp_le_exp]
    linarith
  have hp : σ ^ r ≤ Real.exp (-4 * m * (r : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hσ.le hdecay _
  have hprod : Γ * (Γ - gap) ≤ (Γ - gap / 2) ^ 2 := by
    nlinarith only [sq_nonneg gap]
  apply (sq_le_sq₀ hu (by positivity)).1
  calc
    u ^ 2 ≤ (Γ ^ n * σ ^ r) * (Γ - gap) ^ n := by
      rw [pow_two]
      exact mul_le_mul hwalk hnorm hu (mul_nonneg (pow_nonneg hΓ _) (pow_nonneg hσ.le _))
    _ = (Γ * (Γ - gap)) ^ n * σ ^ r := by rw [mul_pow]; ring
    _ ≤ ((Γ - gap / 2) ^ 2) ^ n * Real.exp (-4 * m * (r : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hΓ hgap) hprod _) hp
        (pow_nonneg hσ.le _) (pow_nonneg (sq_nonneg _) _)
    _ = _ := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n, ← Real.exp_nat_mul, mul_comm]
      congr 2
      ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Sum the expected nonnegative entries of the dominating Neumann series.
The denominator is the gap between the lower endpoint `t₀` and the
improved geometric base. -/
theorem integral_neumann_entries_le (f : ℕ → Ω → ℝ) {A a t₀ : ℝ}
    (ha : 0 ≤ a) (ht : a < t₀)
    (hint : ∀ n, Integrable (f n) μ) (hnonneg : ∀ n ω, 0 ≤ f n ω)
    (hmean : ∀ n, (∫ ω, f n ω ∂μ) ≤ A * a ^ n) :
    (∫ ω, (∑' n, f n ω / t₀ ^ (n + 1)) ∂μ) ≤ A / (t₀ - a) := by
  have ht₀ := ha.trans_lt ht
  let g := fun (n : ℕ) (ω : Ω) => f n ω / t₀ ^ (n + 1)
  have hgint (n : ℕ) : Integrable (g n) μ := (hint n).div_const _
  have hgnonneg (n : ℕ) (ω : Ω) : 0 ≤ g n ω := div_nonneg (hnonneg n ω) (pow_nonneg ht₀.le _)
  have hg (n : ℕ) : (∫ ω, g n ω ∂μ) ≤ (A / t₀) * (a / t₀) ^ n := by
    dsimp [g]
    rw [integral_div]
    calc
      _ ≤ A * a ^ n / t₀ ^ (n + 1) :=
        div_le_div_of_nonneg_right (hmean n) (pow_nonneg ht₀.le _)
      _ = _ := by rw [div_pow, pow_succ]; field_simp
  have hs := (hasSum_geometric_of_lt_one (div_nonneg ha ht₀.le) ((div_lt_one ht₀).2 ht)).mul_left
    (A / t₀)
  have hsg : Summable (fun n => ∫ ω, g n ω ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (hgnonneg n)) hg hs.summable
  have hnorm : (fun n => ∫ ω, ‖g n ω‖ ∂μ) = fun n => ∫ ω, g n ω ∂μ := by
    funext n
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => Real.norm_of_nonneg (hgnonneg n ω)
  change (∫ ω, (∑' n, g n ω) ∂μ) ≤ _
  rw [← integral_tsum_of_summable_integral_norm hgint (by simpa only [hnorm] using hsg)]
  calc
    _ ≤ ∑' n, (A / t₀) * (a / t₀) ^ n := hsg.tsum_le_tsum hg hs.summable
    _ = _ := by rw [hs.tsum_eq]; field_simp

/-- Apply Markov to the dominating inverse entries, then take the union
over the finitely many pairs in the box. -/
theorem prob_initial_entry_failure_le {ι : Type*} [Fintype ι] [IsFiniteMeasure μ]
    (G : ι → ι → Ω → ℝ) (distance : ι → ι → ℝ) {A b m : ℝ}
    (hA : 0 ≤ A) (hm : 0 ≤ m) (hdist : ∀ x y, 0 ≤ distance x y)
    (hint : ∀ x y, Integrable (G x y) μ) (hnonneg : ∀ x y, 0 ≤ᵐ[μ] G x y)
    (hmean : ∀ x y, (∫ ω, G x y ω ∂μ) ≤ A * Real.exp (-2 * m * distance x y)) :
    μ.real {ω | ∃ x y, Real.exp (b - m * distance x y) ≤ G x y ω} ≤
      (Fintype.card ι : ℝ) ^ 2 * A * Real.exp (-b) := by
  classical
  have hpair (x y : ι) :
      μ.real {ω | Real.exp (b - m * distance x y) ≤ G x y ω} ≤ A * Real.exp (-b) := by
    have hmkv := (mul_meas_ge_le_integral_of_nonneg (hnonneg x y) (hint x y)
      (Real.exp (b - m * distance x y))).trans (hmean x y)
    have hcomp : A * Real.exp (-2 * m * distance x y) ≤
        Real.exp (b - m * distance x y) * (A * Real.exp (-b)) := by
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith only [mul_nonneg hm (hdist x y)])) hA
    exact le_of_mul_le_mul_left (hmkv.trans hcomp) (Real.exp_pos _)
  let event (z : ι × ι) := {ω | Real.exp (b - m * distance z.1 z.2) ≤ G z.1 z.2 ω}
  have hset : {ω | ∃ x y, Real.exp (b - m * distance x y) ≤ G x y ω} =
      ⋃ z, event z := by
    ext ω
    simp [event]
  rw [hset]
  calc
    _ ≤ ∑ z, μ.real (event z) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : ι × ι, A * Real.exp (-b) := Finset.sum_le_sum fun z _ => hpair z.1 z.2
    _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul, pow_two, mul_assoc]

end QuantumPercolation
