import QuantumPercolation.ScaleTest
import Mathlib.Algebra.BigOperators.Intervals

/-! The discretized piecewise-linear weight in Section 7. The cell
distances are integers, so the slope on each unit interval is enough. -/

namespace QuantumPercolation.Finite

open Finset

variable {ι : Type}

/-- Unit intervals on which the weight decreases, counted only once
even when the exceptional-site intervals overlap. -/
def decreasingEdges (G : Finset ι) (r : ι → ℕ) (R : ℕ) : Finset ℕ :=
  G.biUnion fun x => Ico (r x - R) (r x)

/-- The radial weight with slope minus one on the chosen intervals
and plus one elsewhere. -/
def glueWeight (B : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, if k ∈ B then -1 else 1

@[simp] theorem glueWeight_zero (B : Finset ℕ) : glueWeight B 0 = 0 := by
  simp [glueWeight]

theorem card_decreasingEdges_le (G : Finset ι) (r : ι → ℕ) (R : ℕ) :
    (decreasingEdges G r R).card ≤ G.card * R := by
  calc
    _ ≤ ∑ x ∈ G, (Ico (r x - R) (r x)).card := card_biUnion_le
    _ ≤ ∑ _x ∈ G, R := by
      apply sum_le_sum
      intro x _
      rw [Nat.card_Ico]
      omega
    _ = _ := by simp

/-- The union of the decreasing intervals costs at most twice its
total length in the weight. -/
theorem glueWeight_bounds (B : Finset ℕ) (n : ℕ) :
    (n : ℝ) - 2 * B.card ≤ glueWeight B n ∧ glueWeight B n ≤ n := by
  have heq : glueWeight B n = (n : ℝ) - 2 * (B ∩ range n).card := by
    have hs : ∀ k : ℕ, (if k ∈ B then (-1 : ℝ) else 1) = 1 - 2 * (if k ∈ B then 1 else 0) := by
      intro k
      split_ifs <;> norm_num
    simp only [glueWeight, hs, sum_sub_distrib, ← mul_sum]
    simp [inter_comm]
  rw [heq]
  have hc : ((B ∩ range n).card : ℝ) ≤ B.card := by
    exact_mod_cast (card_le_card inter_subset_left)
  exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) (B ∩ range n).card]⟩

/-- The radial weight is 1-Lipschitz. -/
theorem abs_glueWeight_sub_le (B : Finset ℕ) (n m : ℕ) :
    |glueWeight B n - glueWeight B m| ≤ |(n : ℝ) - m| := by
  wlog hm : m ≤ n generalizing m n
  · rw [abs_sub_comm, abs_sub_comm (n : ℝ)]
    exact this m n (by omega)
  rw [glueWeight, glueWeight, ← sum_Ico_eq_sub _ hm, abs_of_nonneg (sub_nonneg.mpr (show (m : ℝ) ≤ n by exact_mod_cast hm))]
  calc
    _ ≤ ∑ k ∈ Ico m n, |if k ∈ B then (-1 : ℝ) else 1| := abs_sum_le_sum_abs _ _
    _ = _ := by
      simp [apply_ite, Nat.card_Ico, Nat.cast_sub hm]

/-- At each exceptional distance at least R, traversing the preceding
R unit intervals increases the weight by exactly R when going backwards. -/
theorem glueWeight_decreasing_interval (G : Finset ι) (r : ι → ℕ) (R : ℕ)
    {x : ι} (hx : x ∈ G) (hRx : R ≤ r x) :
    glueWeight (decreasingEdges G r R) (r x - R) =
      glueWeight (decreasingEdges G r R) (r x) + R := by
  let B := decreasingEdges G r R
  have hsum : glueWeight B (r x) - glueWeight B (r x - R) = -(R : ℝ) := by
    rw [glueWeight, glueWeight, ← sum_Ico_eq_sub _ (Nat.sub_le _ _)]
    calc
      _ = ∑ _k ∈ Ico (r x - R) (r x), (-1 : ℝ) := by
        apply sum_congr rfl
        intro k hk
        have hmem : k ∈ B := by
          unfold B decreasingEdges
          exact mem_biUnion.mpr ⟨x, hx, hk⟩
        rw [if_pos hmem]
      _ = _ := by simp [Nat.card_Ico, Nat.sub_sub_self hRx]
  linarith

end QuantumPercolation.Finite
