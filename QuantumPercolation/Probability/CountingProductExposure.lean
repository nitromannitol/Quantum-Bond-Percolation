import QuantumPercolation.Probability.ConditionalLayerCoins
import QuantumPercolation.Probability.CountingStripExposure

/-! The successive strip updates sample the same independent original
bits as a single product sample. -/

namespace QuantumPercolation

open FiniteLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Resampling a fixed strip in an independent Bernoulli array
preserves the canonical product measure. -/
theorem product_bind_stripTransition_eq (q : unitInterval) (strip : Finset ι) :
    (product (fun _ : ι => bernoulli q q.2.1 q.2.2)).bind
      (fun sample => stripTransition strip sample q.2.1 q.2.2) =
      product (fun _ : ι => bernoulli q q.2.1 q.2.2) := by
  classical
  let P := product (fun _ : ι => bernoulli q q.2.1 q.2.2)
  let Q := product (fun _ : strip => bernoulli q q.2.1 q.2.2)
  let J := P.joint (fun _ => Q)
  let update := fun xy : (ι → Bool) × (strip → Bool) => revealStrip strip xy.1 xy.2
  let combine := fun xy : (ι → Bool) × (strip → Bool) => Sum.elim xy.1 xy.2
  let pick : ι → ι ⊕ strip := fun i =>
    if hi : i ∈ strip then Sum.inr ⟨i, hi⟩ else Sum.inl i
  have hinj : Function.Injective pick := by
    intro i j hij
    have h := congrArg (Sum.elim id Subtype.val) hij
    simpa [pick, apply_dite (Sum.elim id Subtype.val)] using h
  have hupdate : update = (fun w i => w (pick i)) ∘ combine := by
    funext xy i
    by_cases hi : i ∈ strip
    · cases h : xy.2 ⟨i, hi⟩ <;> simp [update, revealStrip, combine, pick, hi, h]
    · simp [update, revealStrip, combine, pick, hi]
  have hbind : P.bind (fun sample => stripTransition strip sample q.2.1 q.2.2) =
      J.map update := by
    apply FiniteLaw.ext
    intro b
    change ∑ a, P.mass a * ((Q.map (revealStrip strip a)).mass b) = _
    rw [mass_map_eq_prob]
    unfold prob
    rw [expect_joint]
    simp_rw [mass_map_eq_prob, prob]
    rfl
  have hsum : J.map combine =
      product (fun _ : ι ⊕ strip => bernoulli q q.2.1 q.2.2) := by
    have h := product_sum (fun _ : ι => bernoulli q q.2.1 q.2.2)
      (fun _ : strip => bernoulli q q.2.1 q.2.2)
    have he : Sum.elim (fun _ : ι => bernoulli q q.2.1 q.2.2)
        (fun _ : strip => bernoulli q q.2.1 q.2.2) =
        fun _ : ι ⊕ strip => bernoulli q q.2.1 q.2.2 := by
      funext i; cases i <;> rfl
    rwa [he] at h
  have hmap : J.map update = (J.map combine).map (fun w i => w (pick i)) := by
    apply FiniteLaw.ext
    intro b
    rw [mass_map_eq_prob, mass_map_eq_prob, prob_map, hupdate]
    rfl
  change P.bind _ = P
  rw [hbind, hmap, hsum, product_bernoulli_map_injective q pick hinj]

/-- The state law in the finite strip iteration is the original
product law at every step. -/
theorem expose_product_strip_eq (q : unitInterval) (strips : ℕ → Finset ι) (n : ℕ) :
    expose (H := fun _ => ι → Bool) (product (fun _ : ι => bernoulli q q.2.1 q.2.2))
      (fun j sample => stripTransition (strips j) sample q.2.1 q.2.2) n =
      product (fun _ : ι => bernoulli q q.2.1 q.2.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [expose, ih, product_bind_stripTransition_eq q]

/-- The final count-dependence bound of Corollary 5.2 holds directly
for the independent original activation sample. -/
theorem prob_radial_count_dependence_product_le (q : unitInterval)
    (count : (ι → Bool) → ℕ) (hcount : Monotone count)
    (old free : Finset ι) (distance : ι → ℕ) (b ρ : ℕ)
    {C volume : ℝ} {m : ℕ} (hρ : Real.exp (3 / 2) ≤ (ρ : ℝ)) (hC : C ≤ ρ)
    (hm : m + 1 ≤ ρ ^ 15) (hvolume : volume ≤ C * (ρ : ℝ) ^ m)
    (hinitial : ∀ sample, (completionWidth count old sample : ℝ) ≤ volume)
    (hstep : ∀ j < ρ ^ 15, ∀ sample,
      (stripTransition (radialStrip free distance (b + j * (ρ ^ 44)) (ρ ^ 44))
        sample q.2.1 q.2.2).expect
          (fun after => (completionWidth count
            (radialRevealSet old free distance b (ρ ^ 44) (j + 1)) after : ℝ)) ≤
        (completionWidth count (radialRevealSet old free distance b (ρ ^ 44) j) sample : ℝ) *
          ((ρ : ℝ) ^ 3)⁻¹) :
    (product (fun _ : ι => bernoulli q q.2.1 q.2.2)).prob
      (fun sample => ∃ completion,
        (∀ i ∈ old ∪ radialStrip free distance b (ρ ^ 59), completion i = sample i) ∧
        count completion ≠ count (fillFree (old ∪ radialStrip free distance b (ρ ^ 59)) sample ⊥)) ≤
      Real.exp (-3 * ((ρ ^ 15 : ℕ) : ℝ)) := by
  have h := prob_radial_count_dependence_le
    (product (fun _ : ι => bernoulli q q.2.1 q.2.2)) count hcount old free distance b ρ
      q.2.1 q.2.2 hρ hC hm hvolume hinitial hstep
  rwa [expose_product_strip_eq q] at h

end QuantumPercolation
