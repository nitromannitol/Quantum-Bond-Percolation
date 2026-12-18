import QuantumPercolation.Probability.CountingScales

/-! Combine the adaptive output law and count comparison at a fixed history. -/

namespace QuantumPercolation.FiniteLaw

theorem totalVariation_nonneg {α : Type*} [Fintype α] (P Q : FiniteLaw α) :
    0 ≤ P.totalVariation Q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

/-- The one-strip contraction in Lemma 5.1, given the deterministic count
ordering on the stopping event and its failure bound. Both forced words
are coupled to the same original bits and mark coins. -/
theorem expect_strip_gap_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ρ : ℕ) (hρ : 1 < ρ)
    (hlarge : 1 + 2 * Real.sqrt ((q * (1 - q))⁻¹) ≤ (ρ : ℝ))
    (offer : Offer) (n : ℕ) (hcap : ∀ w, offerCount offer n w ≤ ρ ^ 44)
    (lower upper : Word Bool n → ℕ) (lo hi : ℕ) (hle : lo ≤ hi)
    (hlo : ∀ w, lo ≤ lower w) (hwidth : ∀ w, lower w ≤ upper w)
    (hhi : ∀ w, upper w ≤ hi) (bad : Word (Bool × Bool) n → Prop)
    (horder : ∀ w, ¬ bad w →
      upper (forcedWord offer false n w) ≤ lower (forcedWord offer true n w))
    (hbad : (wordLaw (markSample hq₀.le hq₁.le
      (show 0 ≤ ((ρ : ℝ) ^ 26)⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hρ) (by decide : 26 ≠ 0))).le) n).prob
        bad ≤ Real.exp (-((ρ : ℝ) ^ 16))) :
    (wordLaw (bernoulli q hq₀.le hq₁.le) n).expect (fun w => (upper w - lower w : ℕ)) ≤
      ((hi - lo : ℕ) : ℝ) * ((ρ : ℝ) ^ 3)⁻¹ := by
  let θ := ((ρ : ℝ) ^ 26)⁻¹
  have hθ₀ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ₁ : θ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hρ) (by decide))
  let P := wordLaw (markSample hq₀.le hq₁.le hθ₀ hθ₁.le) n
  let Q := wordLaw (bernoulli q hq₀.le hq₁.le) n
  let C := Real.sqrt ((q * (1 - q))⁻¹)
  have hqv : 0 < q * (1 - q) := mul_pos hq₀ (sub_pos.mpr hq₁)
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have htv (ell : Bool) : (P.map (forcedWord offer ell n)).totalVariation Q ≤ C / (ρ : ℝ) ^ 4 := by
    apply (sq_le_sq₀ (totalVariation_nonneg _ _) (div_nonneg (Real.sqrt_nonneg _) (by positivity))).1
    have hsq : (C / (ρ : ℝ) ^ 4) ^ 2 = ((ρ : ℝ) ^ 8)⁻¹ / (q * (1 - q)) := by
      rw [div_pow, show C ^ 2 = (q * (1 - q))⁻¹ from Real.sq_sqrt (inv_nonneg.mpr hqv.le),
        ← pow_mul]
      ring
    rw [hsq]
    exact totalVariation_sq_strip hq₀ hq₁ ρ hρ offer ell n hcap
  have hcmp := count_gap_le Q P (forcedWord offer false n) (forcedWord offer true n)
    (fun w => (lower w : ℝ)) (fun w => (upper w : ℝ))
    (show (lo : ℝ) ≤ hi by exact_mod_cast hle)
    (fun w => by exact_mod_cast hlo w) (fun w => by exact_mod_cast (hwidth w).trans (hhi w))
    (fun w => by exact_mod_cast (hlo w).trans (hwidth w)) (fun w => by exact_mod_cast hhi w)
    bad hbad (fun w hw => by exact_mod_cast horder w hw) (htv false) (htv true)
  have hcast (w : Word Bool n) : ((upper w - lower w : ℕ) : ℝ) =
      (upper w : ℝ) - (lower w : ℝ) := Nat.cast_sub (hwidth w)
  simp only [hcast, Nat.cast_sub hle]
  calc
    _ ≤ (Real.exp (-((ρ : ℝ) ^ 16)) + C / (ρ : ℝ) ^ 4 + C / (ρ : ℝ) ^ 4) *
        ((hi : ℝ) - lo) := hcmp
    _ = (Real.exp (-((ρ : ℝ) ^ 16)) + 2 * C / (ρ : ℝ) ^ 4) * ((hi : ℝ) - lo) := by ring
    _ ≤ _ := by
      rw [mul_comm ((hi : ℝ) - lo)]
      exact mul_le_mul_of_nonneg_right (strip_loss_le (by exact_mod_cast (show 1 ≤ ρ by omega))
        hlarge) (sub_nonneg.mpr (by exact_mod_cast hle))

/-- A zero extreme gap makes every completion have the same count.
This applies to real-valued activations when the strict count is monotone. -/
theorem count_eq_of_extreme_gap_zero {α : Type*} [Preorder α] [OrderBot α] [OrderTop α]
    (count : α → ℕ) (hmono : Monotone count) (hgap : count ⊤ - count ⊥ = 0) (a : α) :
    count a = count ⊥ :=
  le_antisymm ((hmono le_top).trans (Nat.sub_eq_zero_iff_le.mp hgap)) (hmono bot_le)

end QuantumPercolation.FiniteLaw
