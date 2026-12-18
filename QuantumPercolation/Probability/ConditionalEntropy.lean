import QuantumPercolation.Probability.Counting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-! The finite relative entropy inequalities used in Section 5.4. -/

open scoped BigOperators

namespace QuantumPercolation.FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Relative entropy of finite laws. The bounds below use strictly positive
point masses. -/
noncomputable def relativeEntropy (P Q : FiniteLaw α) : ℝ :=
  P.expect (fun a => Real.log (P.mass a / Q.mass a))

private theorem hellinger_term_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ p * Real.log (p / q) + q - p := by
  have hsp := Real.sqrt_pos.2 hp
  have hsq := Real.sqrt_pos.2 hq
  have hp₂ := Real.sq_sqrt hp.le
  have hq₂ := Real.sq_sqrt hq.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsq hsp)
  have hlog_eq : Real.log (p / q) = -2 * Real.log (Real.sqrt q / Real.sqrt p) := by
    calc
      _ = Real.log ((Real.sqrt p) ^ 2 / (Real.sqrt q) ^ 2) := by rw [hp₂, hq₂]
      _ = _ := by
        rw [Real.log_div (pow_ne_zero _ hsp.ne') (pow_ne_zero _ hsq.ne'),
          Real.log_div hsq.ne' hsp.ne', Real.log_pow, Real.log_pow]
        push_cast
        ring
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * p by positivity)
  have hdiv : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    have hpdiv : p / Real.sqrt p = Real.sqrt p :=
      (div_eq_iff hsp.ne').2 (by simpa only [pow_two] using hp₂.symm)
    calc
      _ = (p / Real.sqrt p) * Real.sqrt q := by ring
      _ = _ := by rw [hpdiv]
  simp only [mul_sub, mul_one, mul_assoc, hdiv] at hmul
  rw [hlog_eq]
  nlinarith only [hmul, hp₂, hq₂]

/-- The squared total variation is bounded by relative entropy. The proof
is the square-root Cauchy–Schwarz estimate followed by `log t ≤ t - 1`. -/
theorem totalVariation_sq_le_relativeEntropy (P Q : FiniteLaw α)
    (hP : ∀ a, 0 < P.mass a) (hQ : ∀ a, 0 < Q.mass a) :
    (P.totalVariation Q) ^ 2 ≤ P.relativeEntropy Q := by
  let f := fun a => Real.sqrt (P.mass a) - Real.sqrt (Q.mass a)
  let g := fun a => Real.sqrt (P.mass a) + Real.sqrt (Q.mass a)
  have hfg (a : α) : |P.mass a - Q.mass a| = |f a| * g a := by
    have h : f a * g a = P.mass a - Q.mass a := by
      dsimp [f, g]
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (P.mass_nonneg a), Real.sq_sqrt (Q.mass_nonneg a)]
    rw [← h, abs_mul, abs_of_nonneg (show 0 ≤ g a by dsimp [g]; positivity)]
  have hg : ∑ a, (g a) ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ a, (2 * P.mass a + 2 * Q.mass a) := by
        apply Finset.sum_le_sum
        intro a _
        dsimp [g]
        nlinarith only [Real.sq_sqrt (P.mass_nonneg a), Real.sq_sqrt (Q.mass_nonneg a),
          sq_nonneg (Real.sqrt (P.mass a) - Real.sqrt (Q.mass a))]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_mass, Q.sum_mass]
        norm_num
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |f a|) g
  simp only [sq_abs, ← hfg] at hcs
  have hf : 0 ≤ ∑ a, (f a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htv : (P.totalVariation Q) ^ 2 ≤ ∑ a, (f a) ^ 2 := by
    unfold totalVariation
    rw [div_pow]
    norm_num
    linarith [hcs.trans (mul_le_mul_of_nonneg_left hg hf)]
  refine htv.trans ?_
  calc
    _ ≤ ∑ a, (P.mass a * Real.log (P.mass a / Q.mass a) + Q.mass a - P.mass a) :=
      Finset.sum_le_sum fun a _ => hellinger_term_le (hP a) (hQ a)
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, P.sum_mass, Q.sum_mass,
        relativeEntropy, expect]
      ring

/-- Joint finite law of the old history and a conditional update. -/
def joint (P : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw (α × β) where
  mass ab := P.mass ab.1 * (K ab.1).mass ab.2
  mass_nonneg ab := mul_nonneg (P.mass_nonneg ab.1) ((K ab.1).mass_nonneg ab.2)
  sum_mass := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_mass, mul_one]

theorem expect_joint (P : FiniteLaw α) (K : α → FiniteLaw β) (f : α × β → ℝ) :
    (P.joint K).expect f = P.expect (fun a => (K a).expect (fun b => f (a, b))) := by
  simp only [expect, Fintype.sum_prod_type, joint, Finset.mul_sum, mul_assoc]

/-- Finite relative entropy chain rule for one appended coordinate. -/
theorem relativeEntropy_joint (P Q : FiniteLaw α) (K L : α → FiniteLaw β)
    (hP : ∀ a, 0 < P.mass a) (hQ : ∀ a, 0 < Q.mass a)
    (hK : ∀ a b, 0 < (K a).mass b) (hL : ∀ a b, 0 < (L a).mass b) :
    (P.joint K).relativeEntropy (Q.joint L) =
      P.relativeEntropy Q + P.expect (fun a => (K a).relativeEntropy (L a)) := by
  unfold relativeEntropy
  rw [expect_joint]
  simp only [expect, joint]
  have hlog (a : α) (b : β) :
      Real.log (P.mass a * (K a).mass b / (Q.mass a * (L a).mass b)) =
        Real.log (P.mass a / Q.mass a) + Real.log ((K a).mass b / (L a).mass b) := by
    rw [mul_div_mul_comm,
      Real.log_mul (div_pos (hP a) (hQ a)).ne' (div_pos (hK a b) (hL a b)).ne']
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [hlog, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass, one_mul]

/-- The Bernoulli point masses: `q` at true and `1 - q` at false. -/
def bernoulli (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : FiniteLaw Bool where
  mass b := if b then q else 1 - q
  mass_nonneg b := by cases b <;> simp [hq₀, sub_nonneg.mpr hq₁]
  sum_mass := by simp

/-- The relative entropy of a Bernoulli update is quadratic in the
change of its parameter, with the variance of the reference in the denominator. -/
theorem relativeEntropy_bernoulli_le {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    (bernoulli p hp₀.le hp₁.le).relativeEntropy (bernoulli q hq₀.le hq₁.le) ≤
      (p - q) ^ 2 / (q * (1 - q)) := by
  have hp' := sub_pos.mpr hp₁
  have hq' := sub_pos.mpr hq₁
  have ht := Real.log_le_sub_one_of_pos (div_pos hp₀ hq₀)
  have hf := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  simp only [relativeEntropy, expect, bernoulli, Fintype.sum_bool, Bool.false_eq_true,
    if_false, if_true]
  calc
    _ ≤ p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left ht hp₀.le) (mul_le_mul_of_nonneg_left hf hp'.le)
    _ = _ := by
      field_simp [hq₀.ne', hq'.ne']
      ring

end QuantumPercolation.FiniteLaw
