import QuantumPercolation.Probability.ConditionalWords
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! Probability of continuing through adaptive mark trials with few successes. -/

namespace QuantumPercolation.FiniteLaw

variable {α β : Type*} [Fintype α]

/-- Finite union bound. -/
theorem prob_exists_le_sum (P : FiniteLaw α) (s : Finset β) (event : β → α → Prop) :
    P.prob (fun a => ∃ b ∈ s, event b a) ≤ ∑ b ∈ s, P.prob (event b) := by
  classical
  simp only [prob, expect]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (P.mass_nonneg a)
  split
  · obtain ⟨b, hb, he⟩ := ‹∃ b ∈ s, event b a›
    have h := Finset.single_le_sum (f := fun c => if event c a then (1 : ℝ) else 0)
      (fun c _ => by split <;> norm_num) hb
    simpa only [if_pos he] using h
  · exact Finset.sum_nonneg fun b _ => by split <;> norm_num

/-- Successive sampling in which a new sample may depend on the full past. -/
def trialLaw (sample : ∀ n, Word α n → FiniteLaw α) : (n : ℕ) → FiniteLaw (Word α n)
  | 0 => ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  | n + 1 => (trialLaw sample n).joint (sample n)

/-- All constrained rounds have continued without a success. Unconstrained
rounds are a deterministic list of possible success times. -/
def followsTrials (failure : ∀ n, Word α n → α → Prop) (unconstrained : ℕ → Prop) :
    ∀ n, Word α n → Prop
  | 0, _ => True
  | n + 1, w => followsTrials failure unconstrained n w.1 ∧
    (unconstrained n ∨ failure n w.1 w.2)

/-- For a prescribed set of rounds, multiply the conditional failure
bounds by iterated expectation. -/
theorem prob_followsTrials_le (sample : ∀ n, Word α n → FiniteLaw α)
    (failure : ∀ n, Word α n → α → Prop) (allowed : Finset ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (hfail : ∀ j w, (sample j w).prob (failure j w) ≤ r) (n : ℕ) :
    (trialLaw sample n).prob (followsTrials failure (· ∈ allowed) n) ≤
      r ^ ((Finset.range n) \ allowed).card := by
  classical
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.empty_sdiff, Finset.card_empty, pow_zero]
    simp [prob, expect, trialLaw, followsTrials]
  | succ n ih =>
    let P := trialLaw sample n
    let old := followsTrials failure (· ∈ allowed) n
    have hstep :
        (trialLaw sample (n + 1)).prob (followsTrials failure (· ∈ allowed) (n + 1)) ≤
          P.prob old * (if n ∈ allowed then 1 else r) := by
      unfold prob
      rw [trialLaw, expect_joint, ← expect_mul_const]
      apply P.expect_mono
      intro w
      by_cases hw : old w
      · by_cases ha : n ∈ allowed
        · have hs : (sample n w).expect (fun _ => 1) = 1 := by simp [expect, sum_mass]
          simpa only [followsTrials, old, hw, ha, true_or, and_self, if_true, one_mul] using hs.le
        · simpa only [followsTrials, old, hw, ha, false_or, true_and, if_true, if_false, one_mul,
            prob] using hfail n w
      · have hs : (sample n w).expect (fun _ => 0) = 0 := by simp [expect]
        simpa only [followsTrials, old, hw, false_and, if_false, zero_mul] using hs.le
    refine hstep.trans ?_
    by_cases ha : n ∈ allowed
    · have hs : Finset.range (n + 1) \ allowed = Finset.range n \ allowed := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_range]
        grind
      simpa only [ha, if_true, mul_one, hs] using ih
    · have hs : Finset.range (n + 1) \ allowed = insert n (Finset.range n \ allowed) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
        grind
      have hn : n ∉ Finset.range n \ allowed := by simp
      rw [if_neg ha, hs, Finset.card_insert_of_notMem hn, pow_succ]
      exact mul_le_mul_of_nonneg_right ih hr

private def allowedLists (n k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (k + 1)).biUnion fun j => (Finset.range n).powersetCard j)

private theorem mem_allowedLists {n k : ℕ} {J : Finset ℕ} :
    J ∈ allowedLists n k ↔ J ⊆ Finset.range n ∧ J.card ≤ k := by
  simp only [allowedLists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
  constructor
  · rintro ⟨_, hj, hs, rfl⟩
    exact ⟨hs, Nat.lt_succ_iff.mp hj⟩
  · rintro ⟨hs, hj⟩
    exact ⟨J.card, Nat.lt_succ_iff.mpr hj, hs, rfl⟩

private theorem card_allowedLists_le (n k : ℕ) : (allowedLists n k).card ≤ (1 + n) ^ k := by
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), ((Finset.range n).powersetCard j).card :=
      Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (k + 1), n.choose j := by
      simp only [Finset.card_powersetCard, Finset.card_range]
    _ ≤ ∑ j ∈ Finset.range (k + 1), n ^ j * 1 ^ (k - j) * k.choose j := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [one_pow, mul_one]
      exact (Nat.choose_le_pow n j).trans
        (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
    _ = _ := by simp only [Nat.add_comm 1 n, add_pow, Nat.cast_id]

/-- The counting of possible success times in Section 5.2. A path that reaches the end
has some list of at most k rounds outside of which it continued and failed.
The conditional bound applies in each unlisted round. -/
theorem prob_reachEnd_le (sample : ∀ n, Word α n → FiniteLaw α)
    (failure : ∀ n, Word α n → α → Prop) (n k : ℕ)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hfail : ∀ j w, (sample j w).prob (failure j w) ≤ r)
    (reachEnd : Word α n → Prop)
    (hcap : ∀ w, reachEnd w → ∃ J ⊆ Finset.range n, J.card ≤ k ∧
      followsTrials failure (· ∈ J) n w) :
    (trialLaw sample n).prob reachEnd ≤ (1 + (n : ℝ)) ^ k * r ^ (n - k) := by
  classical
  let P := trialLaw sample n
  have hJ (J : Finset ℕ) (hmem : J ∈ allowedLists n k) :
      P.prob (followsTrials failure (· ∈ J) n) ≤ r ^ (n - k) := by
    have ⟨hsubset, hcard⟩ := mem_allowedLists.mp hmem
    refine (prob_followsTrials_le sample failure J hr₀ hfail n).trans ?_
    rw [Finset.card_sdiff_of_subset hsubset, Finset.card_range]
    exact pow_le_pow_of_le_one hr₀ hr₁ (Nat.sub_le_sub_left hcard n)
  calc
    _ ≤ P.prob (fun w => ∃ J ∈ allowedLists n k, followsTrials failure (· ∈ J) n w) := by
      apply P.prob_mono
      intro w hw
      obtain ⟨J, hs, hc, hf⟩ := hcap w hw
      exact ⟨J, mem_allowedLists.mpr ⟨hs, hc⟩, hf⟩
    _ ≤ ∑ J ∈ allowedLists n k, P.prob (followsTrials failure (· ∈ J) n) :=
      P.prob_exists_le_sum _ _
    _ ≤ ∑ _ ∈ allowedLists n k, r ^ (n - k) := Finset.sum_le_sum hJ
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr₀ _)
      exact_mod_cast card_allowedLists_le n k

end QuantumPercolation.FiniteLaw
