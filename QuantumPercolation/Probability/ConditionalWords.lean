import QuantumPercolation.Probability.ConditionalMarks

/-! A predictable forcing procedure on finite words and its full law bound. -/

namespace QuantumPercolation.FiniteLaw

universe u

/-- The prefix of length `n+1` consists of a prefix of length `n`
and the next sample, in exposure order. -/
abbrev Word (γ : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Word γ n × γ

@[reducible] instance wordFintype {γ : Type*} [Fintype γ] : ∀ n, Fintype (Word γ n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd (Word γ n) γ (wordFintype n) ‹Fintype γ›

/-- The independent word law in exposure order. -/
def wordLaw {γ : Type*} [Fintype γ] (P : FiniteLaw γ) : (n : ℕ) → FiniteLaw (Word γ n)
  | 0 => ⟨fun _ => 1, fun _ => zero_le_one, by simp [Word]⟩
  | n + 1 => (wordLaw P n).joint (fun _ => P)

theorem wordLaw_mass_pos {γ : Type*} [Fintype γ] (P : FiniteLaw γ)
    (hP : ∀ a, 0 < P.mass a) : ∀ n w, 0 < (wordLaw P n).mass w
  | 0, _ => zero_lt_one
  | n + 1, w => mul_pos (wordLaw_mass_pos P hP n w.1) (hP w.2)

/-- The original bit and independent mark coin at one position. -/
def markSample {q θ : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    FiniteLaw (Bool × Bool) :=
  (bernoulli q hq₀ hq₁).joint (fun _ => bernoulli θ hθ₀ hθ₁)

/-- The offered sites are decided before seeing the original bit or the
mark coin at that site. The same rule can decide an entire layer at once. -/
abbrev Offer := ∀ n, Word (Bool × Bool) n → Bool

def forcedWord (offer : Offer) (ell : Bool) : ∀ n, Word (Bool × Bool) n → Word Bool n
  | 0, _ => PUnit.unit
  | n + 1, w => (forcedWord offer ell n w.1, forceBit ell (offer n w.1) w.2)

def offerCount (offer : Offer) : ∀ n, Word (Bool × Bool) n → ℕ
  | 0, _ => 0
  | n + 1, w => offerCount offer n w.1 + if offer n w.1 then 1 else 0

/-- The actual law after forcing the offered successful marks to `ell`. -/
noncomputable def forcedWordLaw {q θ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (offer : Offer) (ell : Bool) (n : ℕ) : FiniteLaw (Word Bool n) :=
  (wordLaw (markSample hq₀.le hq₁.le hθ₀ hθ₁.le) n).map (forcedWord offer ell n)

theorem forcedWordLaw_succ {q θ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (offer : Offer) (ell : Bool) (n : ℕ) :
    forcedWordLaw hq₀ hq₁ hθ₀ hθ₁ offer ell (n + 1) =
      (forcedWordLaw hq₀ hq₁ hθ₀ hθ₁ offer ell n).joint
        ((wordLaw (markSample hq₀.le hq₁.le hθ₀ hθ₁.le) n).forcedKernel
          (forcedWord offer ell n) (offer n) hq₀ hq₁ hθ₀ hθ₁ ell) :=
  (wordLaw _ n).map_joint_forceBit (forcedWord offer ell n) (offer n) hq₀ hq₁ hθ₀ hθ₁ ell

theorem forcedWordLaw_mass_pos {q θ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (offer : Offer) (ell : Bool) : ∀ n w, 0 < (forcedWordLaw hq₀ hq₁ hθ₀ hθ₁ offer ell n).mass w
  | 0, w => by
    classical
    cases w
    simp [forcedWordLaw, wordLaw, map, forcedWord, wordFintype]
  | n + 1, w => by
    rw [forcedWordLaw_succ]
    exact mul_pos (forcedWordLaw_mass_pos hq₀ hq₁ hθ₀ hθ₁ offer ell n w.1)
      ((wordLaw _ n).forcedKernel_mass_pos (forcedWord offer ell n) (offer n)
        hq₀ hq₁ hθ₀ hθ₁ ell w.1 w.2)

private theorem expect_offerCount_succ (P : FiniteLaw (Bool × Bool)) (offer : Offer) (n : ℕ) :
    (wordLaw P (n + 1)).expect (fun w => (offerCount offer (n + 1) w : ℝ)) =
      (wordLaw P n).expect (fun w => (offerCount offer n w : ℝ)) +
        (wordLaw P n).prob (fun w => offer n w = true) := by
  classical
  rw [wordLaw, expect_joint]
  simp only [expect, offerCount, ← Finset.sum_mul, sum_mass, one_mul,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add, Finset.sum_add_distrib, prob]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : offer n w = true
  · simp only [if_pos hw]
  · simp only [if_neg hw]

/-- The finite chain rule bounds the word entropy by the expected number
of offers, with the quadratic factor from each Bernoulli update. -/
theorem relativeEntropy_forcedWordLaw_le {q θ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (offer : Offer) (ell : Bool) (n : ℕ) :
    (forcedWordLaw hq₀ hq₁ hθ₀ hθ₁ offer ell n).relativeEntropy
        (wordLaw (bernoulli q hq₀.le hq₁.le) n) ≤
      (θ ^ 2 / (q * (1 - q))) *
        (wordLaw (markSample hq₀.le hq₁.le hθ₀ hθ₁.le) n).expect
          (fun w => (offerCount offer n w : ℝ)) := by
  let Q := bernoulli q hq₀.le hq₁.le
  let R := markSample hq₀.le hq₁.le hθ₀ hθ₁.le
  let c := θ ^ 2 / (q * (1 - q))
  have hQ (b : Bool) : 0 < Q.mass b := by
    cases b
    · exact sub_pos.mpr hq₁
    · exact hq₀
  change (forcedWordLaw hq₀ hq₁ hθ₀ hθ₁ offer ell n).relativeEntropy (wordLaw Q n) ≤
    c * (wordLaw R n).expect (fun w => (offerCount offer n w : ℝ))
  induction n with
  | zero =>
    classical
    simp [forcedWordLaw, forcedWord, relativeEntropy, expect, map, wordLaw, Word, offerCount]
  | succ n ih =>
    let P := wordLaw R n
    let f := forcedWord offer ell n
    let K := P.forcedKernel f (offer n) hq₀ hq₁ hθ₀ hθ₁ ell
    rw [forcedWordLaw_succ, wordLaw, relativeEntropy_joint, expect_offerCount_succ]
    · change (P.map f).relativeEntropy (wordLaw Q n) +
        (P.map f).expect (fun b => (K b).relativeEntropy Q) ≤
          c * (P.expect (fun w => (offerCount offer n w : ℝ)) + P.prob (fun w => offer n w = true))
      rw [mul_add, ← P.expect_offerProb f (offer n), mul_comm c ((P.map f).expect _),
        ← expect_mul_const]
      apply add_le_add ih
      apply (P.map f).expect_mono
      intro b
      rw [mul_comm]
      have hp := P.forcedParameter_mem_Ioo f (offer n) hq₀ hq₁ hθ₀ hθ₁ ell b
      exact relativeEntropy_forced_le hq₀ hq₁ (P.offerProb_nonneg f (offer n) b)
        (P.offerProb_le_one f (offer n) b) ell rfl hp.1 hp.2
    · exact forcedWordLaw_mass_pos hq₀ hq₁ hθ₀ hθ₁ offer ell n
    · exact wordLaw_mass_pos Q hQ n
    · exact P.forcedKernel_mass_pos f (offer n) hq₀ hq₁ hθ₀ hθ₁ ell
    · exact fun _ => hQ

/-- The finite output law estimate of Section 5.4 for a pathwise bound on the number of
offers. The prefix is the actual output prefix for the fixed forced value. -/
theorem totalVariation_sq_forcedWordLaw_le {q θ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (offer : Offer) (ell : Bool) (n M : ℕ) (hcap : ∀ w, offerCount offer n w ≤ M) :
    ((forcedWordLaw hq₀ hq₁ hθ₀ hθ₁ offer ell n).totalVariation
      (wordLaw (bernoulli q hq₀.le hq₁.le) n)) ^ 2 ≤ θ ^ 2 / (q * (1 - q)) * M := by
  have hQ (b : Bool) : 0 < (bernoulli q hq₀.le hq₁.le).mass b := by
    cases b
    · exact sub_pos.mpr hq₁
    · exact hq₀
  refine (totalVariation_sq_le_relativeEntropy _ _
    (forcedWordLaw_mass_pos hq₀ hq₁ hθ₀ hθ₁ offer ell n)
    (wordLaw_mass_pos _ hQ n)).trans
    ((relativeEntropy_forcedWordLaw_le hq₀ hq₁ hθ₀ hθ₁ offer ell n).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (mul_nonneg hq₀.le (sub_nonneg.mpr hq₁.le)))
  let R := wordLaw (markSample hq₀.le hq₁.le hθ₀ hθ₁.le) n
  calc
    _ ≤ R.expect (fun _ => (M : ℝ)) := R.expect_mono fun w => by exact_mod_cast hcap w
    _ = _ := by rw [expect, ← Finset.sum_mul, R.sum_mass, one_mul]

end QuantumPercolation.FiniteLaw
