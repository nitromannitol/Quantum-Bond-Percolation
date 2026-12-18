import QuantumPercolation.Probability.CountingStrip

/-! Extreme completions and count widths for the Section 5 iteration. -/

namespace QuantumPercolation

variable {ι γ : Type*} [DecidableEq ι] [Preorder γ] [OrderBot γ] [OrderTop γ]

/-- Fix the revealed coordinates, assigning a common value to every
coordinate that remains free. -/
def fillFree (revealed : Finset ι) (sample : ι → γ) (fill : γ) : ι → γ :=
  fun i => if i ∈ revealed then sample i else fill

/-- Width of the strict count interval after a finite set of activations
has been exposed. -/
def completionWidth (count : (ι → γ) → ℕ) (revealed : Finset ι) (sample : ι → γ) : ℕ :=
  count (fillFree revealed sample ⊤) - count (fillFree revealed sample ⊥)

theorem fillFree_extremes (revealed : Finset ι) {sample completion : ι → γ}
    (hagree : ∀ i ∈ revealed, completion i = sample i) :
    fillFree revealed sample ⊥ ≤ completion ∧ completion ≤ fillFree revealed sample ⊤ := by
  constructor
  · intro i
    by_cases hi : i ∈ revealed
    · simp [fillFree, hi, hagree i hi]
    · simp [fillFree, hi, bot_le]
  · intro i
    by_cases hi : i ∈ revealed
    · simp [fillFree, hi, hagree i hi]
    · simp [fillFree, hi, le_top]

/-- Adding reveals shrinks the width for a monotone count. -/
theorem completionWidth_antitone (count : (ι → γ) → ℕ) (hcount : Monotone count)
    (revealed₁ revealed₂ : Finset ι) (hsub : revealed₁ ⊆ revealed₂) (sample : ι → γ) :
    completionWidth count revealed₂ sample ≤ completionWidth count revealed₁ sample := by
  have htop := hcount ((fillFree_extremes revealed₁ (completion := fillFree revealed₂ sample ⊤)
    (fun i hi => if_pos (hsub hi))).2)
  have hbot := hcount ((fillFree_extremes revealed₁ (completion := fillFree revealed₂ sample ⊥)
    (fun i hi => if_pos (hsub hi))).1)
  unfold completionWidth
  omega

/-- Vanishing width is precisely the event that all completions have the
same count. With `γ = Set.Icc (0 : ℝ) 1` this includes every continuous
completion, although the exposed variables were binary. -/
theorem completionWidth_eq_zero_iff (count : (ι → γ) → ℕ) (hcount : Monotone count)
    (revealed : Finset ι) (sample : ι → γ) :
    completionWidth count revealed sample = 0 ↔
      ∀ completion, (∀ i ∈ revealed, completion i = sample i) →
        count completion = count (fillFree revealed sample ⊥) := by
  constructor
  · intro h completion hagree
    have ⟨hl, hu⟩ := fillFree_extremes revealed hagree
    exact le_antisymm ((hcount hu).trans (Nat.sub_eq_zero_iff_le.mp h)) (hcount hl)
  · intro h
    have htop := h (fillFree revealed sample ⊤) (fun i hi => if_pos hi)
    exact Nat.sub_eq_zero_iff_le.mpr htop.le

/-- Split a finite sample into the old interior, the next strip, and
the remaining tail. The strips and tail are disjoint by construction. -/
def fillStrip (interior strip : Finset ι) (oldSample stripSample : ι → γ) (tail : γ) :
    ι → γ :=
  fun i => if i ∈ interior then oldSample i else if i ∈ strip then stripSample i else tail

omit [Preorder γ] [OrderBot γ] [OrderTop γ] in
/-- The two choices of tail activation in the paper are exactly the
extreme completions after revealing the original strip. -/
theorem fillStrip_eq_fillFree (interior strip : Finset ι) (oldSample stripSample : ι → γ)
    (tail : γ) :
    fillStrip interior strip oldSample stripSample tail =
      fillFree (interior ∪ strip) (fun i => if i ∈ interior then oldSample i else stripSample i) tail := by
  funext i
  by_cases hi : i ∈ interior <;> by_cases hs : i ∈ strip <;>
    simp [fillStrip, fillFree, hi, hs]

end QuantumPercolation
