import QuantumPercolation.Probability.ConditionalTrials

/-! Conditional failures of the offered coins and the exponent of Section 5.2. -/

namespace QuantumPercolation.FiniteLaw

variable {α : Type*} [Fintype α]

theorem prob_not (P : FiniteLaw α) (event : α → Prop) :
    P.prob (fun a => ¬ event a) = 1 - P.prob event := by
  classical
  calc
    _ = P.expect (fun a => 1 - (if event a then 1 else 0)) := by
      unfold prob
      apply congrArg P.expect
      funext a
      by_cases ha : event a <;> simp [ha]
    _ = _ := by
      rw [expect_sub]
      simp only [prob, expect, mul_one, P.sum_mass]

/-- If some site with a large coordinate is offered a coin of rate θ,
continuing with no such site marked has conditional probability at most
`1-θ`. Independence among the other coins is immaterial for this bound. -/
theorem prob_no_good_mark_le {ι : Type*} (P : FiniteLaw α)
    (hit : ι → α → Prop) (good : Set ι) (continues : α → Prop) {θ : ℝ}
    (hwitness : ∃ i ∈ good, θ ≤ P.prob (hit i)) :
    P.prob (fun a => continues a ∧ ∀ i ∈ good, ¬ hit i a) ≤ 1 - θ := by
  obtain ⟨i, hi, hcoin⟩ := hwitness
  calc
    _ ≤ P.prob (fun a => ¬ hit i a) := P.prob_mono (fun _ ha => ha.2 i hi)
    _ ≤ _ := by rw [prob_not]; exact sub_le_sub_left hcoin _

/-- The success-list bound for `ρ⁴³` layers and rate `ρ⁻²⁶` is
at most `exp(-ρ¹⁶)` at large scales. -/
theorem stopping_scale_bound (ρ k : ℕ) (hρ : 2 ≤ ρ) (hk : k ≤ ρ ^ 16)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ) :
    (1 + ((ρ ^ 43 : ℕ) : ℝ)) ^ k * (1 - (((ρ : ℝ) ^ 26)⁻¹)) ^ (ρ ^ 43 - k) ≤
      Real.exp (-((ρ : ℝ) ^ 16)) := by
  let R := (ρ : ℝ)
  let θ := (R ^ 26)⁻¹
  have hR : 2 ≤ R := by dsimp [R]; exact_mod_cast hρ
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by positivity
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ₁ : θ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hR₁)
  have hkn : k ≤ ρ ^ 43 := hk.trans (pow_le_pow_right₀ (by omega) (by decide))
  have hlog : Real.log (1 + R ^ 43) ≤ 44 * Real.log R := by
    have hpow : 1 + R ^ 43 ≤ R ^ 44 := calc
      _ ≤ 2 * R ^ 43 := by linarith only [one_le_pow₀ hR₁ (n := 43)]
      _ ≤ R * R ^ 43 := mul_le_mul_of_nonneg_right hR (pow_nonneg hR₀.le _)
      _ = R ^ 44 := by rw [pow_succ R 43, mul_comm]
    have h := Real.log_le_log (by positivity : 0 < 1 + R ^ 43) hpow
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have ht : θ * R ^ 43 = R ^ 17 := by dsimp [θ]; field_simp [hR₀.ne']
  have htk : θ * (k : ℝ) ≤ 1 := by
    have hk' : (k : ℝ) ≤ R ^ 16 := by dsimp [R]; exact_mod_cast hk
    have h : (k : ℝ) ≤ R ^ 26 := hk'.trans (pow_le_pow_right₀ hR₁ (by decide))
    exact (mul_le_mul_of_nonneg_left h hθ₀).trans_eq (inv_mul_cancel₀ (pow_ne_zero _ hR₀.ne'))
  have hlog' : (k : ℝ) * Real.log (1 + R ^ 43) ≤
      R ^ 16 * (R - 2) := by
    have hk' : (k : ℝ) ≤ R ^ 16 := by dsimp [R]; exact_mod_cast hk
    exact mul_le_mul hk' (hlog.trans (by linarith only [hlarge]))
      (Real.log_nonneg (by linarith only [pow_nonneg hR₀.le 43])) (pow_nonneg hR₀.le 16)
  have hone : 1 - θ ≤ Real.exp (-θ) := by
    linarith only [Real.add_one_le_exp (-θ)]
  have hcast : ((ρ ^ 43 - k : ℕ) : ℝ) = R ^ 43 - (k : ℝ) := by
    rw [Nat.cast_sub hkn, Nat.cast_pow]
  change (1 + ((ρ ^ 43 : ℕ) : ℝ)) ^ k * (1 - θ) ^ (ρ ^ 43 - k) ≤ Real.exp (-(R ^ 16))
  rw [Nat.cast_pow]
  change (1 + R ^ 43) ^ k * (1 - θ) ^ (ρ ^ 43 - k) ≤ _
  calc
    _ ≤ (1 + R ^ 43) ^ k * Real.exp (-θ) ^ (ρ ^ 43 - k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hθ₁) hone _) (by positivity)
    _ = Real.exp ((k : ℝ) * Real.log (1 + R ^ 43) - θ * (R ^ 43 - (k : ℝ))) := by
      have hpow : (1 + R ^ 43) ^ k = Real.exp ((k : ℝ) * Real.log (1 + R ^ 43)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [hpow, ← Real.exp_nat_mul, hcast, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [mul_sub, ht, pow_succ R 16]
      nlinarith only [hlog', htk, one_le_pow₀ hR₁ (n := 16)]

/-- Success times, read from a complete path of the adaptive trial. -/
noncomputable def successTimes (success : ∀ j, Word α j → α → Prop) :
    ∀ n, Word α n → Finset ℕ
  | 0, _ => ∅
  | n + 1, w => by
    classical
    exact if success n w.1 w.2 then insert n (successTimes success n w.1)
      else successTimes success n w.1

/-- A path reaches the end only if every round was active. -/
def activeThrough (active : ∀ j, Word α j → Prop) : ∀ n, Word α n → Prop
  | 0, _ => True
  | n + 1, w => activeThrough active n w.1 ∧ active n w.1

omit [Fintype α] in
private theorem successTimes_subset_range (success : ∀ j, Word α j → α → Prop)
    (n : ℕ) (w : Word α n) :
    successTimes success n w ⊆ Finset.range n := by
  classical
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    have hs := (ih w.1).trans (Finset.range_mono (Nat.le_succ n))
    rw [successTimes]
    split
    · exact Finset.insert_subset (Finset.mem_range.mpr (Nat.lt_succ_self n)) hs
    · exact hs

omit [Fintype α] in
private theorem followsTrials_of_active (active : ∀ j, Word α j → Prop)
    (success : ∀ j, Word α j → α → Prop) (n : ℕ) (w : Word α n) (J : Finset ℕ)
    (hactive : activeThrough active n w) (hsuccess : successTimes success n w ⊆ J) :
    followsTrials (fun j v a => active j v ∧ ¬ success j v a) (· ∈ J) n w := by
  classical
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hprior, hnow⟩ := hactive
    change followsTrials _ _ n w.1 ∧ (n ∈ J ∨ active n w.1 ∧ ¬ success n w.1 w.2)
    by_cases h : success n w.1 w.2
    · rw [successTimes, if_pos h] at hsuccess
      exact ⟨ih w.1 hprior (Finset.subset_insert _ _ |>.trans hsuccess),
        Or.inl (hsuccess (Finset.mem_insert_self _ _))⟩
    · rw [successTimes, if_neg h] at hsuccess
      exact ⟨ih w.1 hprior hsuccess, Or.inr ⟨hnow, h⟩⟩

/-- The stopping probability for the actual adaptive success count. The
rank argument is needed only on paths that stay active through all rounds.
At each active history at least one qualifying coin gives success. -/
theorem prob_activeThrough_le_exp (sample : ∀ j, Word α j → FiniteLaw α)
    (active : ∀ j, Word α j → Prop) (success : ∀ j, Word α j → α → Prop)
    (ρ k : ℕ) (hρ : 2 ≤ ρ) (hk : k ≤ ρ ^ 16)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (hθ : ∀ j w, active j w → ((ρ : ℝ) ^ 26)⁻¹ ≤ (sample j w).prob (success j w))
    (hrank : ∀ w, activeThrough active (ρ ^ 43) w →
      (successTimes success (ρ ^ 43) w).card ≤ k) :
    (trialLaw sample (ρ ^ 43)).prob (activeThrough active (ρ ^ 43)) ≤
      Real.exp (-((ρ : ℝ) ^ 16)) := by
  let θ := ((ρ : ℝ) ^ 26)⁻¹
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ₁ : θ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ ρ by omega)))
  refine (prob_reachEnd_le sample (fun j w a => active j w ∧ ¬ success j w a)
    (ρ ^ 43) k (sub_nonneg.mpr hθ₁) (by linarith)
    ?_ (activeThrough active (ρ ^ 43)) ?_).trans (stopping_scale_bound ρ k hρ hk hlarge)
  · intro j w
    by_cases h : active j w
    · simp only [h, true_and, prob_not]
      exact sub_le_sub_left (hθ j w h) _
    · simp only [h, false_and, prob, expect, if_false, mul_zero, Finset.sum_const_zero]
      exact sub_nonneg.mpr hθ₁
  · intro w hw
    exact ⟨successTimes success _ w, successTimes_subset_range success _ w,
      hrank w hw, followsTrials_of_active active success _ w _ hw (Finset.Subset.rfl)⟩

end QuantumPercolation.FiniteLaw
