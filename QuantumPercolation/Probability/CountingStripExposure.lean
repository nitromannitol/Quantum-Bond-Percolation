import QuantumPercolation.Probability.ConditionalWordOrder
import QuantumPercolation.Probability.CountingCompletion
import QuantumPercolation.Probability.CountingRadial

/-! Apply the strip contraction to the residual width of an actual
monotone count after revealing the original variables. -/

namespace QuantumPercolation

open FiniteLaw

variable {ι γ : Type*} [DecidableEq ι] [Preorder γ] [OrderBot γ] [OrderTop γ]

/-- Keep the old sample except at the newly revealed sites, where the
sampled Boolean activates a bottom or top value. -/
def revealStrip (strip : Finset ι) (sample : ι → γ) (bits : strip → Bool) : ι → γ :=
  fun i => if hi : i ∈ strip then (if bits ⟨i, hi⟩ then ⊤ else ⊥) else sample i

/-- The transition law of a fresh strip is its Boolean product law
followed by updating the sampled values. -/
noncomputable def stripTransition [Fintype ι] [Fintype γ]
    (strip : Finset ι) (sample : ι → γ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    FiniteLaw (ι → γ) :=
  (product (fun _ : strip => bernoulli q hq₀ hq₁)).map (revealStrip strip sample)

/-- The count at tail zero or one after a strip word has been exposed. -/
def countAfterStrip (count : (ι → γ) → ℕ) (old strip : Finset ι) (sample : ι → γ)
    {n : ℕ} (order : Fin n ≃ strip) (word : Word Bool n) (tail : γ) : ℕ :=
  count (fillFree (old ∪ strip)
    (revealStrip strip sample (fun i => wordEquivFin Bool n word (order.symm i))) tail)

/-- The next residual width contracts by exactly `ρ⁻³` when the
two forced words satisfy the count order of Section 5.3 on the stopping event.
The expectation samples the original, unmodified product bits. -/
theorem expect_completionWidth_stripTransition_le [Fintype ι] [Fintype γ]
    (count : (ι → γ) → ℕ) (hcount : Monotone count) (old strip : Finset ι)
    (hdisj : Disjoint old strip) (sample : ι → γ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ρ : ℕ) (hρ : 1 < ρ)
    (hlarge : 1 + 2 * Real.sqrt ((q * (1 - q))⁻¹) ≤ (ρ : ℝ))
    {n : ℕ} (order : Fin n ≃ strip)
    (offer : Offer) (hcap : ∀ w, offerCount offer n w ≤ ρ ^ 44)
    (bad : Word (Bool × Bool) n → Prop)
    (horder : ∀ w, ¬ bad w →
      countAfterStrip count old strip sample order (forcedWord offer false n w) ⊤ ≤
        countAfterStrip count old strip sample order (forcedWord offer true n w) ⊥)
    (hbad : (wordLaw (markSample hq₀.le hq₁.le
      (show 0 ≤ ((ρ : ℝ) ^ 26)⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hρ) (by decide : 26 ≠ 0))).le) n).prob
        bad ≤ Real.exp (-((ρ : ℝ) ^ 16))) :
    (stripTransition strip sample hq₀.le hq₁.le).expect
        (fun extended => (completionWidth count (old ∪ strip) extended : ℝ)) ≤
      (completionWidth count old sample : ℝ) * ((ρ : ℝ) ^ 3)⁻¹ := by
  let next (w : Word Bool n) :=
    revealStrip strip sample (fun i => wordEquivFin Bool n w (order.symm i))
  have agree (w : Word Bool n) (tail : γ) (i : ι) (hi : i ∈ old) :
      fillFree (old ∪ strip) (next w) tail i = sample i := by
    simp [fillFree, next, revealStrip, hi, Finset.disjoint_left.mp hdisj hi]
  have lohi : count (fillFree old sample ⊥) ≤ count (fillFree old sample ⊤) := by
    apply hcount
    intro i
    by_cases h : i ∈ old <;> simp [fillFree, h]
  have hlo (w : Word Bool n) : count (fillFree old sample ⊥) ≤
      countAfterStrip count old strip sample order w ⊥ :=
    hcount (fillFree_extremes old (agree w ⊥)).1
  have hhi (w : Word Bool n) : countAfterStrip count old strip sample order w ⊤ ≤
      count (fillFree old sample ⊤) := hcount (fillFree_extremes old (agree w ⊤)).2
  have hwidth (w : Word Bool n) : countAfterStrip count old strip sample order w ⊥ ≤
      countAfterStrip count old strip sample order w ⊤ := by
    apply hcount
    intro i
    by_cases h : i ∈ old ∪ strip <;> simp [fillFree, h]
  rw [stripTransition, expect_map, ← wordLaw_map_sites _ n order, expect_map]
  exact expect_strip_gap_le hq₀ hq₁ ρ hρ hlarge offer n hcap
    (fun w => countAfterStrip count old strip sample order w ⊥)
    (fun w => countAfterStrip count old strip sample order w ⊤)
    (count (fillFree old sample ⊥)) (count (fillFree old sample ⊤)) lohi hlo hwidth hhi bad horder hbad

/-- The sites seen after `j` successive radial strips. -/
def radialRevealSet (old free : Finset ι) (distance : ι → ℕ) (b width j : ℕ) : Finset ι :=
  old ∪ ((Finset.range j).biUnion fun k => radialStrip free distance (b + k * width) width)

theorem radialRevealSet_zero (old free : Finset ι) (distance : ι → ℕ) (b width : ℕ) :
    radialRevealSet old free distance b width 0 = old := by simp [radialRevealSet]

theorem radialRevealSet_succ (old free : Finset ι) (distance : ι → ℕ) (b width j : ℕ) :
    radialRevealSet old free distance b width (j + 1) =
      radialRevealSet old free distance b width j ∪ radialStrip free distance (b + j * width) width := by
  ext i
  simp only [radialRevealSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro (hi | ⟨k, hk, hki⟩)
    · exact Or.inl (Or.inl hi)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl (Or.inr ⟨k, hlt, hki⟩)
      · exact Or.inr hki
  · rintro ((hi | ⟨k, hk, hki⟩) | hi)
    · exact Or.inl hi
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hki⟩
    · exact Or.inr ⟨j, Nat.lt_succ_self j, hi⟩

/-- Every next strip is disjoint from the currently recorded coordinates. -/
theorem radialRevealSet_disjoint (old free : Finset ι) (distance : ι → ℕ) (b width j : ℕ)
    (hdisj : Disjoint old free) :
    Disjoint (radialRevealSet old free distance b width j)
      (radialStrip free distance (b + j * width) width) := by
  rw [Finset.disjoint_left]
  intro x hx hj
  simp only [radialRevealSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx
  rcases hx with hx | ⟨k, hkj, hk⟩
  · exact Finset.disjoint_left.mp hdisj hx (mem_radialStrip.mp hj).1
  · exact Finset.disjoint_left.mp (radialStrip_disjoint free distance b width hkj.ne) hk hj

/-- Under successive original-strip updates, the residual probability
of a completion-dependent count is at most `exp(-3ρ¹⁵)`. The local
contraction hypothesis is discharged by
`expect_completionWidth_stripTransition_le` with the stopping and order
inputs at the specified history. -/
theorem prob_radial_count_dependence_le [Fintype ι] [Fintype γ]
    (P : FiniteLaw (ι → γ)) (count : (ι → γ) → ℕ) (hcount : Monotone count)
    (old free : Finset ι) (distance : ι → ℕ) (b ρ : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {C volume : ℝ} {m : ℕ} (hρ : Real.exp (3 / 2) ≤ (ρ : ℝ)) (hC : C ≤ ρ)
    (hm : m + 1 ≤ ρ ^ 15) (hvolume : volume ≤ C * (ρ : ℝ) ^ m)
    (hinitial : ∀ sample, (completionWidth count old sample : ℝ) ≤ volume)
    (hstep : ∀ j < ρ ^ 15, ∀ sample,
      (stripTransition (radialStrip free distance (b + j * (ρ ^ 44)) (ρ ^ 44)) sample hq₀ hq₁).expect
          (fun after => (completionWidth count
            (radialRevealSet old free distance b (ρ ^ 44) (j + 1)) after : ℝ)) ≤
        (completionWidth count (radialRevealSet old free distance b (ρ ^ 44) j) sample : ℝ) *
          ((ρ : ℝ) ^ 3)⁻¹) :
    (expose (H := fun _ => ι → γ) P
      (fun j sample => stripTransition (radialStrip free distance (b + j * (ρ ^ 44)) (ρ ^ 44))
        sample hq₀ hq₁) (ρ ^ 15)).prob
      (fun sample => ∃ completion,
        (∀ i ∈ old ∪ radialStrip free distance b (ρ ^ 59), completion i = sample i) ∧
        count completion ≠ count (fillFree (old ∪ radialStrip free distance b (ρ ^ 59)) sample ⊥)) ≤
      Real.exp (-3 * ((ρ ^ 15 : ℕ) : ℝ)) := by
  classical
  have hρ₀ : 0 < ρ := by exact_mod_cast ((Real.exp_pos _).trans_le hρ)
  let goalSet := old ∪ radialStrip free distance b (ρ ^ 59)
  let next := fun (j : ℕ) (sample : ι → γ) =>
    stripTransition (radialStrip free distance (b + j * (ρ ^ 44)) (ρ ^ 44)) sample hq₀ hq₁
  let gap := fun j sample => completionWidth count (radialRevealSet old free distance b (ρ ^ 44) j) sample
  have hind : ∀ a, (gap 0 a : ℝ) ≤ volume := by simpa only [gap, radialRevealSet_zero] using hinitial
  have h := prob_tail_expose (H := fun _ => ι → γ) P next gap ρ hρ hC hm hvolume hind hstep
  have hset : radialRevealSet old free distance b (ρ ^ 44) (ρ ^ 15) = goalSet := by
    rw [radialRevealSet, radialStrip_shells free distance b ρ hρ₀]
  have hevent (sample : ι → γ) :
      (∃ completion, (∀ i ∈ goalSet, completion i = sample i) ∧
        count completion ≠ count (fillFree goalSet sample ⊥)) ↔ 0 < gap (ρ ^ 15) sample := by
    change _ ↔ 0 < completionWidth count (radialRevealSet old free distance b (ρ ^ 44) (ρ ^ 15)) sample
    rw [hset, Nat.pos_iff_ne_zero]
    change _ ↔ ¬ completionWidth count goalSet sample = 0
    rw [completionWidth_eq_zero_iff count hcount]
    push Not
    rfl
  change (expose (H := fun _ => ι → γ) P next (ρ ^ 15)).prob
    (fun sample => ∃ completion, (∀ i ∈ goalSet, completion i = sample i) ∧
      count completion ≠ count (fillFree goalSet sample ⊥)) ≤ _
  simpa only [hevent] using h

end QuantumPercolation
