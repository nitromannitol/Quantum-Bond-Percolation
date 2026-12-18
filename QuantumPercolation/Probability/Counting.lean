import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite expectations, the count comparison, and iteration over revealed strips. -/

open scoped BigOperators

namespace QuantumPercolation

/-- A probability law on a finite type, with real point masses. -/
structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  mass_nonneg : ∀ a, 0 ≤ mass a
  sum_mass : ∑ a, mass a = 1

namespace FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite expectation. -/
def expect (P : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ a, P.mass a * f a

theorem expect_mono (P : FiniteLaw α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    P.expect f ≤ P.expect g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.mass_nonneg a)

theorem expect_mul_const (P : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    P.expect (fun a => f a * c) = P.expect f * c := by
  simp only [expect, Finset.sum_mul, mul_assoc]

theorem expect_sub (P : FiniteLaw α) (f g : α → ℝ) :
    P.expect (fun a => f a - g a) = P.expect f - P.expect g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

/-- Probability of an event, by summing its indicator. -/
noncomputable def prob (P : FiniteLaw α) (s : α → Prop) : ℝ := by
  classical
  exact P.expect (fun a => if s a then 1 else 0)

/-- Push a law forward along a function on finite sets. -/
noncomputable def map (P : FiniteLaw α) (f : α → β) : FiniteLaw β := by
  classical
  refine ⟨fun b => ∑ a, if f a = b then P.mass a else 0, ?_, ?_⟩
  · intro b
    exact Finset.sum_nonneg fun a _ => by split <;> simp [P.mass_nonneg a]
  · rw [Finset.sum_comm]
    simpa using P.sum_mass

theorem expect_map (P : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (P.map f).expect g = P.expect (g ∘ f) := by
  classical
  simp only [expect, map, Finset.sum_mul, ite_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  simp

/-- Average a finite conditional law against the law of the current history. -/
def bind (P : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw β where
  mass b := ∑ a, P.mass a * (K a).mass b
  mass_nonneg b := Finset.sum_nonneg fun a _ =>
    mul_nonneg (P.mass_nonneg a) ((K a).mass_nonneg b)
  sum_mass := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_mass, mul_one]

theorem expect_bind (P : FiniteLaw α) (K : α → FiniteLaw β) (f : β → ℝ) :
    (P.bind K).expect f = P.expect (fun a => (K a).expect f) := by
  simp only [expect, bind, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, Finset.mul_sum]

/-- Total variation with the usual factor of one half. -/
noncomputable def totalVariation (P Q : FiniteLaw α) : ℝ :=
  (∑ a, |P.mass a - Q.mass a|) / 2

theorem totalVariation_comm (P Q : FiniteLaw α) :
    P.totalVariation Q = Q.totalVariation P := by
  simp only [totalVariation, abs_sub_comm]

/-- A test with range in `[lo, hi]` changes in expectation by at most its
range length times the total variation distance. -/
theorem abs_expect_sub_le_totalVariation (P Q : FiniteLaw α) (f : α → ℝ)
    {lo hi : ℝ} (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi) :
    |P.expect f - Q.expect f| ≤ P.totalVariation Q * (hi - lo) := by
  have hcenter (a : α) : |f a - (lo + hi) / 2| ≤ (hi - lo) / 2 := by
    rw [abs_le]
    constructor
    · linarith [hlo a]
    · linarith [hhi a]
  have hmass : ∑ a, (P.mass a - Q.mass a) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_mass, Q.sum_mass, sub_self]
  have hsum :
      P.expect f - Q.expect f =
        ∑ a, (P.mass a - Q.mass a) * (f a - (lo + hi) / 2) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, zero_mul, sub_zero]
    simp only [expect, sub_mul, Finset.sum_sub_distrib]
  rw [hsum]
  calc
    _ ≤ ∑ a, |(P.mass a - Q.mass a) * (f a - (lo + hi) / 2)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ a, |P.mass a - Q.mass a| * ((hi - lo) / 2) :=
      Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hcenter a) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, totalVariation]; ring

/-- The one-strip bound of Lemma 5.1 from two marginal-law comparisons and the
ordering of the counts on the successful stopping event. -/
theorem count_gap_le (Q : FiniteLaw α) (P : FiniteLaw β) (minus plus : β → α)
    (lower upper : α → ℝ) {lo hi ε εminus εplus : ℝ} (hle : lo ≤ hi)
    (hlo₀ : ∀ a, lo ≤ lower a) (hhi₀ : ∀ a, lower a ≤ hi)
    (hlo₁ : ∀ a, lo ≤ upper a) (hhi₁ : ∀ a, upper a ≤ hi)
    (bad : β → Prop) (hbad : P.prob bad ≤ ε)
    (horder : ∀ b, ¬ bad b → upper (minus b) ≤ lower (plus b))
    (hminus : (P.map minus).totalVariation Q ≤ εminus)
    (hplus : (P.map plus).totalVariation Q ≤ εplus) :
    Q.expect (fun a => upper a - lower a) ≤ (ε + εminus + εplus) * (hi - lo) := by
  classical
  have hwidth := sub_nonneg.mpr hle
  have hu := le_trans (le_abs_self _)
    (abs_expect_sub_le_totalVariation Q (P.map minus) upper hlo₁ hhi₁)
  have hl := le_trans (le_abs_self _)
    (abs_expect_sub_le_totalVariation (P.map plus) Q lower hlo₀ hhi₀)
  rw [totalVariation_comm Q, expect_map] at hu
  rw [expect_map] at hl
  have hcouple : P.expect (upper ∘ minus) - P.expect (lower ∘ plus) ≤
      ε * (hi - lo) := by
    rw [← expect_sub]
    calc
      _ ≤ P.expect (fun b => (if bad b then 1 else 0) * (hi - lo)) := by
        apply P.expect_mono
        intro b
        by_cases hb : bad b
        · simpa only [Function.comp_apply, if_pos hb, one_mul] using
            sub_le_sub (hhi₁ (minus b)) (hlo₀ (plus b))
        · simpa only [Function.comp_apply, if_neg hb, zero_mul] using
            sub_nonpos.mpr (horder b hb)
      _ = P.prob bad * (hi - lo) := P.expect_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hbad hwidth
  rw [expect_sub]
  linarith [mul_le_mul_of_nonneg_right hminus hwidth,
    mul_le_mul_of_nonneg_right hplus hwidth]

/-- The law after successively exposing the next strip at each history.
The state can be a different finite type at each step. -/
def expose {H : ℕ → Type*} [∀ n, Fintype (H n)] (P : FiniteLaw (H 0))
    (next : ∀ n, H n → FiniteLaw (H (n + 1))) : (n : ℕ) → FiniteLaw (H n)
  | 0 => P
  | n + 1 => (expose P next n).bind (next n)

/-- Uniform conditional contraction of the residual count gap iterates
over the original strips. -/
theorem expect_gap_expose {H : ℕ → Type*} [∀ n, Fintype (H n)]
    (P : FiniteLaw (H 0)) (next : ∀ n, H n → FiniteLaw (H (n + 1)))
    (gap : ∀ n, H n → ℕ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (hstep : ∀ j < n, ∀ a, (next j a).expect (fun b => (gap (j + 1) b : ℝ)) ≤
      (gap j a : ℝ) * r) :
    (expose P next n).expect (fun a => (gap n a : ℝ)) ≤
      P.expect (fun a => (gap 0 a : ℝ)) * r ^ n := by
  induction n with
  | zero => simp only [expose, pow_zero, mul_one, le_refl]
  | succ n ih =>
    rw [expose, expect_bind, pow_succ, ← mul_assoc]
    calc
      _ ≤ (expose P next n).expect (fun a => (gap n a : ℝ) * r) :=
        (expose P next n).expect_mono (hstep n (Nat.lt_succ_self n))
      _ ≤ _ := by
        rw [expect_mul_const]
        exact mul_le_mul_of_nonneg_right (ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hr

/-- Markov at one for the residual nonnegative integer count gap. -/
theorem prob_pos_le_expect (P : FiniteLaw α) (gap : α → ℕ) :
    P.prob (fun a => 0 < gap a) ≤ P.expect (fun a => (gap a : ℝ)) := by
  classical
  apply P.expect_mono
  intro a
  split
  · exact_mod_cast (show 1 ≤ gap a from ‹0 < gap a›)
  · exact Nat.cast_nonneg _

/-- After the specified number of strips, the probability that the
two extreme counts still differ is bounded by the initial volume times
the iterated contraction. -/
theorem prob_gap_expose {H : ℕ → Type*} [∀ n, Fintype (H n)]
    (P : FiniteLaw (H 0)) (next : ∀ n, H n → FiniteLaw (H (n + 1)))
    (gap : ∀ n, H n → ℕ) {r volume : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (hstep : ∀ j < n, ∀ a, (next j a).expect (fun b => (gap (j + 1) b : ℝ)) ≤
      (gap j a : ℝ) * r) (hvolume : ∀ a, (gap 0 a : ℝ) ≤ volume) :
    (expose P next n).prob (fun a => 0 < gap n a) ≤ volume * r ^ n := by
  refine (prob_pos_le_expect _ _).trans ((expect_gap_expose P next gap hr n hstep).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr n)
  calc
    _ ≤ P.expect (fun _ => volume) := P.expect_mono hvolume
    _ = volume := by rw [expect, ← Finset.sum_mul, P.sum_mass, one_mul]

end FiniteLaw
end QuantumPercolation
