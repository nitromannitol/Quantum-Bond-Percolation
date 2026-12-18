import QuantumPercolation.Probability.ConditionalActualReadiness
import QuantumPercolation.Probability.CountingLargeScales

/-! Parent-neighborhood volume and eventual numerical bounds in Sections 4.2 to 4.4. -/

open LatticeProb Filter

namespace QuantumPercolation

variable {d : ℕ}

/-- A box enlarged by L on every face. -/
noncomputable def parentPlusBox (base : Site d) (s L : ℕ) : Finset (CellIndex d) :=
  cellBox (fun i => base i - L) (s + 2 * L)

theorem mem_parentPlusBox (base : Site d) {s L : ℕ} (hs : 0 < s) (hL : 1 ≤ L)
    (x : CellIndex d) :
    x ∈ parentPlusBox base s L ↔ ∃ y ∈ cellBox base s, cellDist y x ≤ L := by
  constructor
  · intro hx
    have hx' := (mem_cellBox _ _ x).mp hx
    let y : CellIndex d := (fun i => max (base i) (min (base i + s - 1) (x.1 i)), x.2)
    refine ⟨y, (mem_cellBox base s y).mpr ?_, max_le ?_ ?_⟩
    · intro i
      change base i ≤ max (base i) (min (base i + s - 1) (x.1 i)) ∧
        max (base i) (min (base i + s - 1) (x.1 i)) < base i + s
      constructor
      · exact le_max_left _ _
      · exact max_lt_iff.mpr ⟨by omega, (min_le_left _ _).trans_lt (by omega)⟩
    · apply (latticeDist_le_iff _ _ _).mpr
      intro i
      have hi := hx' i
      change (max (base i) (min (base i + s - 1) (x.1 i)) - x.1 i).natAbs ≤ L
      omega
    · split <;> omega
  · rintro ⟨y, hy, hdist⟩
    apply (mem_cellBox _ _ _).mpr
    intro i
    have hi := (mem_cellBox base s y).mp hy i
    have hd := (latticeDist_le_iff y.1 x.1 L).mp ((le_max_left _ _).trans hdist) i
    change base i - (L : ℤ) ≤ x.1 i ∧ x.1 i < base i - (L : ℤ) + (s + 2 * L : ℕ)
    omega

theorem parentPlusBox_card_le (base : Site d) {s L : ℕ}
    (hd : 0 < d) (hs : s ≤ 100 * L) :
    (parentPlusBox base s L).card ≤ 2 ^ (d - 1) * (102 * L) ^ d := by
  rw [parentPlusBox, card_cellBox _ _ hd]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- The jump exponent gives L^ν ≤ 2ρ¹⁵. -/
theorem readiness_stretch_bound (hd : 0 < d) (ρ L : ℕ) (hupper : L ≤ 2 * ρ ^ (300 * d)) :
    (L : ℝ) ^ stretch d ≤ 2 * ((ρ ^ 15 : ℕ) : ℝ) := by
  have hν : 0 < stretch d := by unfold stretch; positivity
  have hν₁ : stretch d ≤ 1 := by
    unfold stretch
    have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_le_one₀ (by positivity) |>.2 (by linarith)
  have hR : (L : ℝ) ≤ 2 * (ρ : ℝ) ^ (300 * d) := by exact_mod_cast hupper
  calc
    _ ≤ (2 * (ρ : ℝ) ^ (300 * d)) ^ stretch d :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hR hν.le
    _ = (2 : ℝ) ^ stretch d * ((ρ : ℝ) ^ (300 * d)) ^ stretch d := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ = (2 : ℝ) ^ stretch d * (ρ : ℝ) ^ (15 : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      congr 2
      unfold stretch
      push_cast
      field_simp
      norm_num
    _ ≤ _ := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      push_cast
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (ρ : ℝ) ^ 15)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hν₁

/-- The product of the parent volume and the per-site exceptional
probability tends to zero uniformly over allowed larger scales and
parent sides. This gives the fixed bound exp(-4) used in the readiness
probability theorem. -/
theorem eventually_readiness_base_le (d : ℕ) (hd : 0 < d) :
    ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, L ≤ 2 * (h ^ (d + 1)) ^ (300 * d) →
      ∀ base : Site d, ∀ s ≤ 100 * L,
      ((parentPlusBox base s L).card : ℝ) *
        (((100 * h : ℕ) : ℝ) ^ (d + 1) * scaleError d h) ≤ Real.exp (-4) := by
  let C : ℝ := (2 : ℝ) ^ (d - 1) * 204 ^ d * 100 ^ (d + 1)
  let N : ℕ := 300*d*d*(d+1) + (d+1)
  have hν : 0 < stretch d := by unfold stretch; positivity
  have hlim := tendsto_rpow_mul_exp_neg_rpow C (N : ℝ) (stretch d) 1 hν zero_lt_one
  have hsmall := ((hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (Iio_mem_nhds (Real.exp_pos (-4))))
  filter_upwards [hsmall] with h hsmall
  intro L hL base s hs
  push_cast
  have hcard := parentPlusBox_card_le base hd hs
  have hsize : (102 * (L : ℝ)) ≤
      204 * (h : ℝ) ^ (300*d*(d+1)) := by
    have hu : (L : ℝ) ≤ 2 * (((h : ℝ) ^ (d + 1)) ^ (300 * d)) := by exact_mod_cast hL
    rw [← pow_mul, Nat.mul_comm (d+1)] at hu
    linarith
  calc
    _ ≤ (2 : ℝ) ^ (d - 1) * (102 * (L : ℝ)) ^ d *
        ((100 * (h : ℝ)) ^ (d + 1) * scaleError d h) := by
      apply mul_le_mul_of_nonneg_right _ (by unfold scaleError; positivity)
      exact_mod_cast hcard
    _ ≤ (2 : ℝ) ^ (d - 1) * (204 * (h : ℝ) ^ (300*d*(d+1))) ^ d *
        ((100 * (h : ℝ)) ^ (d + 1) * scaleError d h) := by
      gcongr
      unfold scaleError
      positivity
    _ = C * (h : ℝ) ^ N * Real.exp (-(h : ℝ)^stretch d) := by
      unfold C N scaleError
      rw [mul_pow, mul_pow, ← pow_mul, pow_add]
      ring_nf
    _ ≤ _ := by
      simpa only [Real.rpow_natCast, neg_one_mul, Function.comp_apply] using hsmall.le

end QuantumPercolation
