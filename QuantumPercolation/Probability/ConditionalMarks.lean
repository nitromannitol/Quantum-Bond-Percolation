import QuantumPercolation.Probability.ConditionalEntropy

/-! Predictable mark offers for the output-law comparison in §5.4. -/

open scoped BigOperators

namespace QuantumPercolation.FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β]

@[ext]
theorem ext {P Q : FiniteLaw α} (h : ∀ a, P.mass a = Q.mass a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

theorem mass_map_eq_prob (P : FiniteLaw α) (f : α → β) (b : β) :
    (P.map f).mass b = P.prob (fun a => f a = b) := by
  classical
  simp only [map, prob, expect, mul_ite, mul_one, mul_zero]

theorem prob_nonneg (P : FiniteLaw α) (s : α → Prop) : 0 ≤ P.prob s := by
  classical
  exact Finset.sum_nonneg fun a _ => mul_nonneg (P.mass_nonneg a) (by
    change 0 ≤ (if s a then (1 : ℝ) else 0)
    split <;> norm_num)

theorem prob_mono (P : FiniteLaw α) {s t : α → Prop} (h : ∀ a, s a → t a) :
    P.prob s ≤ P.prob t := by
  classical
  apply P.expect_mono
  intro a
  by_cases ha : s a
  · simp [ha, h a ha]
  · simp only [if_neg ha]
    split <;> norm_num

/-- The conditional probability of offering a mark, conditioned on the
output prefix. A prefix of zero mass is assigned conditional probability zero. -/
noncomputable def offerProb (P : FiniteLaw α) (output : α → β) (offer : α → Bool) (b : β) : ℝ :=
  P.prob (fun a => output a = b ∧ offer a = true) / (P.map output).mass b

theorem offerProb_nonneg (P : FiniteLaw α) (output : α → β) (offer : α → Bool) (b : β) :
    0 ≤ P.offerProb output offer b :=
  div_nonneg (P.prob_nonneg _) ((P.map output).mass_nonneg b)

theorem offerProb_le_one (P : FiniteLaw α) (output : α → β) (offer : α → Bool) (b : β) :
    P.offerProb output offer b ≤ 1 := by
  have hle : P.prob (fun a => output a = b ∧ offer a = true) ≤ (P.map output).mass b := by
    rw [mass_map_eq_prob]
    exact P.prob_mono fun _ ha => ha.1
  rcases ((P.map output).mass_nonneg b).eq_or_lt with h | h
  · simp [offerProb, ← h]
  · exact (div_le_one₀ h).2 hle

theorem mass_mul_offerProb (P : FiniteLaw α) (output : α → β) (offer : α → Bool) (b : β) :
    (P.map output).mass b * P.offerProb output offer b =
      P.prob (fun a => output a = b ∧ offer a = true) := by
  by_cases h : (P.map output).mass b = 0
  · have hle : P.prob (fun a => output a = b ∧ offer a = true) ≤ 0 := by
      rw [← h, mass_map_eq_prob]
      exact P.prob_mono fun _ ha => ha.1
    simp only [h, zero_mul, le_antisymm hle (P.prob_nonneg _)]
  · simp only [offerProb]
    field_simp

/-- Averaging over the output prefix recovers the unconditional offer probability. -/
theorem expect_offerProb (P : FiniteLaw α) (output : α → β) (offer : α → Bool) :
    (P.map output).expect (P.offerProb output offer) = P.prob (fun a => offer a = true) := by
  classical
  simp only [expect, mass_mul_offerProb, prob, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : offer a = true
  · simp [h]
  · simp [h]

/-- Whatever the hidden history, only a successful offered coin overwrites
the original bit. -/
def forceBit (ell eligible : Bool) (sample : Bool × Bool) : Bool :=
  if eligible && sample.2 then ell else sample.1

private theorem forceBit_mass_true {q θ : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (ell eligible : Bool) :
    (((bernoulli q hq₀ hq₁).joint (fun _ => bernoulli θ hθ₀ hθ₁)).map
      (forceBit ell eligible)).mass true =
        q + θ * ((if ell then 1 else 0) - q) * (if eligible then 1 else 0) := by
  classical
  cases ell <;> cases eligible <;>
    simp [map, forceBit, Fintype.sum_prod_type, joint, bernoulli] <;> ring

/-- Conditioned on the output prefix, the next true mass is
`q + θ (ell - q) π`. This is written as a joint-mass identity so it
also handles zero-mass prefixes. -/
theorem forceBit_joint_mass_true (P : FiniteLaw α) (output : α → β) (offer : α → Bool)
    {q θ : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ell : Bool) (b : β) :
    ((P.joint (fun _ => (bernoulli q hq₀ hq₁).joint (fun _ => bernoulli θ hθ₀ hθ₁))).map
      (fun ax => (output ax.1, forceBit ell (offer ax.1) ax.2))).mass (b, true) =
        (P.map output).mass b *
          (q + θ * ((if ell then 1 else 0) - q) * P.offerProb output offer b) := by
  classical
  let Q := (bernoulli q hq₀ hq₁).joint (fun _ => bernoulli θ hθ₀ hθ₁)
  have hfiber :
      ((P.joint (fun _ => Q)).map
        (fun ax => (output ax.1, forceBit ell (offer ax.1) ax.2))).mass (b, true) =
        ∑ a, if output a = b then P.mass a * (Q.map (forceBit ell (offer a))).mass true else 0 := by
    simp only [map, Fintype.sum_prod_type, Prod.mk.injEq, joint]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : output a = b
    · simp only [ha, true_and, if_true, Finset.mul_sum, mul_ite, mul_zero]
    · simp [ha]
  change ((P.joint (fun _ => Q)).map
    (fun ax => (output ax.1, forceBit ell (offer ax.1) ax.2))).mass (b, true) = _
  rw [hfiber]
  simp only [Q, forceBit_mass_true]
  let c : ℝ := θ * ((if ell then 1 else 0) - q)
  have hterm (a : α) :
      (if output a = b then P.mass a * (q + c * (if offer a then 1 else 0)) else 0) =
        (if output a = b then P.mass a else 0) * q +
        (if output a = b ∧ offer a = true then P.mass a else 0) * c := by
    by_cases ha : output a = b <;> cases offer a <;> simp [ha, mul_add]
  change (∑ a, if output a = b then P.mass a * (q + c * (if offer a then 1 else 0)) else 0) =
    (P.map output).mass b * (q + c * P.offerProb output offer b)
  simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hh : (∑ a, if output a = b ∧ offer a = true then P.mass a else 0) =
      P.prob (fun a => output a = b ∧ offer a = true) := by
    simp only [prob, expect, mul_ite, mul_one, mul_zero]
  rw [hh, ← mass_mul_offerProb, mul_add]
  change (P.map output).mass b * q + _ = _
  ring

/-- One conditional output has entropy at most the offer probability times
`θ²/(q(1-q))`. -/
theorem relativeEntropy_forced_le {q θ π : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) (ell : Bool)
    {p : ℝ} (hp : p = q + θ * ((if ell then 1 else 0) - q) * π)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    (bernoulli p hp₀.le hp₁.le).relativeEntropy (bernoulli q hq₀.le hq₁.le) ≤
      (θ ^ 2 / (q * (1 - q))) * π := by
  refine (relativeEntropy_bernoulli_le hp₀ hp₁ hq₀ hq₁).trans ?_
  have hd : 0 < q * (1 - q) := mul_pos hq₀ (sub_pos.mpr hq₁)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  have hell : ((if ell then (1 : ℝ) else 0) - q) ^ 2 ≤ 1 := by
    cases ell <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      nlinarith only [hq₀, hq₁, mul_nonneg hq₀.le (sub_nonneg.mpr hq₁.le)]
  have hπ : π ^ 2 ≤ π := by nlinarith only [mul_nonneg hπ₀ (sub_nonneg.mpr hπ₁)]
  rw [hp]
  calc
    _ = θ ^ 2 * (((if ell then (1 : ℝ) else 0) - q) ^ 2 * π ^ 2) := by ring
    _ ≤ θ ^ 2 * (1 * π) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hell hπ (sq_nonneg π) zero_le_one) (sq_nonneg θ)
    _ = _ := by rw [one_mul]

/-- The conditional parameter of the bit after predictable forcing. -/
noncomputable def forcedParameter (P : FiniteLaw α) (output : α → β) (offer : α → Bool)
    (q θ : ℝ) (ell : Bool) (b : β) : ℝ :=
  q + θ * ((if ell then 1 else 0) - q) * P.offerProb output offer b

theorem forcedParameter_mem_Ioo (P : FiniteLaw α) (output : α → β) (offer : α → Bool)
    {q θ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (ell : Bool) (b : β) :
    0 < P.forcedParameter output offer q θ ell b ∧
      P.forcedParameter output offer q θ ell b < 1 := by
  let m := θ * P.offerProb output offer b
  have hm₀ : 0 ≤ m := mul_nonneg hθ₀ (P.offerProb_nonneg output offer b)
  have hm₁ : m < 1 := calc
    m ≤ θ * 1 := mul_le_mul_of_nonneg_left (P.offerProb_le_one output offer b) hθ₀
    _ < 1 := by rwa [mul_one]
  have hp : P.forcedParameter output offer q θ ell b =
      (1 - m) * q + m * (if ell then 1 else 0) := by unfold forcedParameter m; ring
  have hq' := sub_pos.mpr hq₁
  have hm' := sub_pos.mpr hm₁
  rw [hp]
  cases ell <;> simp only [Bool.false_eq_true, if_false, if_true, mul_zero, mul_one, add_zero] <;>
    constructor <;> nlinarith only [mul_pos hm' hq₀, mul_pos hm' hq', hm₀, hm₁]

/-- Given a prefix, the next output is Bernoulli with the forced parameter. -/
noncomputable def forcedKernel (P : FiniteLaw α) (output : α → β) (offer : α → Bool)
    {q θ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (ell : Bool) (b : β) : FiniteLaw Bool :=
  let h := P.forcedParameter_mem_Ioo output offer hq₀ hq₁ hθ₀ hθ₁ ell b
  bernoulli (P.forcedParameter output offer q θ ell b) h.1.le h.2.le

theorem forcedKernel_mass_pos (P : FiniteLaw α) (output : α → β) (offer : α → Bool)
    {q θ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (ell : Bool) (b : β) (v : Bool) :
    0 < (P.forcedKernel output offer hq₀ hq₁ hθ₀ hθ₁ ell b).mass v := by
  have h := P.forcedParameter_mem_Ioo output offer hq₀ hq₁ hθ₀ hθ₁ ell b
  cases v
  · exact sub_pos.mpr h.2
  · exact h.1

private theorem sum_map_joint_mass {γ : Type*} [Fintype γ] (P : FiniteLaw α)
    (Q : FiniteLaw γ) (f : α → β) (g : α → γ → Bool) (b : β) :
    (∑ v, ((P.joint (fun _ => Q)).map (fun ax => (f ax.1, g ax.1 ax.2))).mass (b, v)) =
      (P.map f).mass b := by
  classical
  simp only [map, Prod.mk.injEq]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : f a = b
  · simp only [ha, true_and, if_true]
    have hinner (x : γ) :
        (∑ v : Bool, if g a x = v then P.mass a * Q.mass x else 0) =
          P.mass a * Q.mass x := by simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [joint, hinner, ← Finset.mul_sum, Q.sum_mass, mul_one]
  · simp [ha]

/-- The output pushforward, including false bits, factors into the old
output law and the conditional Bernoulli law. -/
theorem map_joint_forceBit (P : FiniteLaw α) (output : α → β) (offer : α → Bool)
    {q θ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (ell : Bool) :
    (P.joint (fun _ => (bernoulli q hq₀.le hq₁.le).joint
      (fun _ => bernoulli θ hθ₀ hθ₁.le))).map
      (fun ax => (output ax.1, forceBit ell (offer ax.1) ax.2)) =
    (P.map output).joint (P.forcedKernel output offer hq₀ hq₁ hθ₀ hθ₁ ell) := by
  let Q := (bernoulli q hq₀.le hq₁.le).joint (fun _ => bernoulli θ hθ₀ hθ₁.le)
  let R := (P.joint (fun _ => Q)).map (fun ax => (output ax.1, forceBit ell (offer ax.1) ax.2))
  let K := P.forcedKernel output offer hq₀ hq₁ hθ₀ hθ₁ ell
  have ht (b : β) : R.mass (b, true) = (P.map output).mass b * (K b).mass true :=
    P.forceBit_joint_mass_true output offer hq₀.le hq₁.le hθ₀ hθ₁.le ell b
  apply FiniteLaw.ext
  rintro ⟨b, v⟩
  cases v
  · change R.mass (b, false) = (P.map output).mass b * (K b).mass false
    have hR := sum_map_joint_mass P Q output (fun a => forceBit ell (offer a)) b
    have hK := (K b).sum_mass
    change (∑ v : Bool, R.mass (b, v)) = _ at hR
    rw [Fintype.sum_bool, ht] at hR
    rw [Fintype.sum_bool] at hK
    have hmul := congrArg ((P.map output).mass b * ·) hK
    simp only [mul_add, mul_one] at hmul
    linarith only [hR, hmul]
  · exact ht b

end QuantumPercolation.FiniteLaw
