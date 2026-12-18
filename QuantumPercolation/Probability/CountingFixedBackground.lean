import QuantumPercolation.Probability.CountingProductExposure
import QuantumPercolation.Probability.CountingStopOrder

/-! Restrict the original sample to the old-free background coordinates,
retaining prescribed frozen and exceptional values in every count. -/

namespace QuantumPercolation

open Matrix Finite FiniteLaw
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fixedOutside (E : Finset ι) (fixed sample : ι → Bool) : ι → Bool :=
  fun i => if i ∈ E then sample i else fixed i

omit [Fintype ι] in
theorem fixedOutside_mono (E : Finset ι) (fixed : ι → Bool) :
    Monotone (fixedOutside E fixed) := by
  intro a b hab i
  by_cases hi : i ∈ E <;> simp [fixedOutside, hi, hab i]

omit [Fintype ι] in
theorem fillFree_fixedOutside_comm (E old : Finset ι)
    (hcover : ∀ i ∉ E, i ∈ old) (fixed sample : ι → Bool) (tail : Bool) :
    fillFree old (fixedOutside E fixed sample) tail =
      fixedOutside E fixed (fillFree old sample tail) := by
  funext i
  by_cases hi : i ∈ E
  · by_cases hj : i ∈ old <;> simp [fillFree, fixedOutside, hi, hj]
  · simp [fillFree, fixedOutside, hi, hcover i hi]

omit [Fintype ι] in
theorem completionWidth_fixedOutside_eq (count : (ι → Bool) → ℕ)
    (E old : Finset ι) (hcover : ∀ i ∉ E, i ∈ old) (fixed sample : ι → Bool) :
    completionWidth (count ∘ fixedOutside E fixed) old sample =
      completionWidth count old (fixedOutside E fixed sample) := by
  unfold completionWidth
  simp only [Function.comp_apply, fillFree_fixedOutside_comm E old hcover]

omit [Fintype ι] in
theorem revealStrip_fixedOutside_comm (E strip : Finset ι) (hstrip : strip ⊆ E)
    (fixed sample : ι → Bool) (bits : strip → Bool) :
    revealStrip strip (fixedOutside E fixed sample) bits =
      fixedOutside E fixed (revealStrip strip sample bits) := by
  funext i
  by_cases hi : i ∈ strip
  · simp [revealStrip, fixedOutside, hi, hstrip hi]
  · simp [revealStrip, fixedOutside, hi]

/-- Strip contraction for the fixed-background count follows from the
same bound with the prescribed values already in the sample. -/
theorem expect_fixedOutside_strip_width_le (count : (ι → Bool) → ℕ)
    (E old strip : Finset ι) (hstrip : strip ⊆ E) (hcover : ∀ i ∉ E, i ∈ old)
    (fixed sample : ι → Bool) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (c : ℝ)
    (hstep : (stripTransition strip (fixedOutside E fixed sample) hq₀ hq₁).expect
      (fun updated => (completionWidth count (old ∪ strip) updated : ℝ)) ≤
        (completionWidth count old (fixedOutside E fixed sample) : ℝ) * c) :
    (stripTransition strip sample hq₀ hq₁).expect
      (fun updated => (completionWidth (count ∘ fixedOutside E fixed) (old ∪ strip) updated : ℝ)) ≤
        (completionWidth (count ∘ fixedOutside E fixed) old sample : ℝ) * c := by
  rw [stripTransition, expect_map] at hstep ⊢
  have he :
      (fun updated => (completionWidth (count ∘ fixedOutside E fixed) (old ∪ strip) updated : ℝ)) ∘
        revealStrip strip sample =
      (fun updated => (completionWidth count (old ∪ strip) updated : ℝ)) ∘
        revealStrip strip (fixedOutside E fixed sample) := by
    funext bits
    change (completionWidth (count ∘ fixedOutside E fixed) (old ∪ strip)
      (revealStrip strip sample bits) : ℝ) =
      (completionWidth count (old ∪ strip) (revealStrip strip (fixedOutside E fixed sample) bits) : ℝ)
    rw [completionWidth_fixedOutside_eq count E (old ∪ strip)
      (fun i hi => Finset.mem_union_left _ (hcover i hi)), ← revealStrip_fixedOutside_comm E strip hstrip]
  rw [he, completionWidth_fixedOutside_eq count E old hcover]
  exact hstep

omit [Fintype ι] in
theorem mem_radialRevealSet_iff (E old : Finset ι) (r : ι → ℕ)
    (b width j : ℕ) (hwidth : 0 < width) (hold : ∀ i, i ∈ old ↔ i ∉ E ∨ r i < b)
    (i : ι) :
    i ∈ radialRevealSet old E r b width j ↔ i ∉ E ∨ r i < b + j * width := by
  rw [radialRevealSet, radialStrip_biUnion E r b width j hwidth]
  simp only [Finset.mem_union, hold, mem_radialStrip]
  constructor
  · rintro ((h | h) | ⟨_, _, h⟩)
    · exact Or.inl h
    · exact Or.inr (by omega)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · by_cases hi : i ∈ E
      · by_cases hr : r i < b
        · exact Or.inl (Or.inr hr)
        · exact Or.inr ⟨hi, by omega, h⟩
      · exact Or.inl (Or.inl hi)

end QuantumPercolation
