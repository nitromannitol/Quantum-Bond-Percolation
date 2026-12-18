import QuantumPercolation.Finite.ParentDeterministic
import QuantumPercolation.ScaleRates

/-! The deterministic parent induction step uniformly over allowed
large scales, parent translates, sampled records and completions. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix Relation Filter

/-- The complete deterministic parent step at all sufficiently large
old scales. The test levels are selected before the shape, sample and
box are given. The only two-count prerequisite is the equality of the
binary extreme strict counts at those levels, and it is unnecessary
when the parent exceptional set is empty. -/
theorem eventually_parent_boxTest_of_two_counts (d : ℕ) (hd : 2 ≤ d)
    {mstar : ℝ} (hmstar : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ L : ℕ,
      (h ^ (d+1)) ^ (300*d) ≤ L → L ≤ 2 * (h ^ (d+1)) ^ (300*d) →
      ∀ z : ℝ, 1 ≤ z →
      ∃ lo hi : ℝ, Transcendental ℚ lo ∧ Transcendental ℚ hi ∧
        lo ∈ testWindow h z ∧ hi ∈ testWindow h z ∧
        ∀ (base : Site d) (s : ℕ), L ≤ s → s ≤ 100*L →
        ∀ (G : Finset (CellIndex d)), G ⊆ cellBox base s →
        G.card ≤ (h ^ (d+1)) ^ 16 →
        ∀ (b : StarPatterns d) (sample : CellIndex d → Bool)
          (F F' : Set (CellIndex d)), F ⊆ F' →
        (∀ x y : F, EqvGen (FrozenStep cellDist F) x y →
          cellDist x.val y.val ≤ ⌊(h : ℝ) ^ (4/5 : ℝ)⌋₊) →
        (∀ x y : F', EqvGen (FrozenStep cellDist F') x y →
          cellDist x.val y.val ≤ ⌊(L : ℝ) ^ (4/5 : ℝ)⌋₊) →
        (∀ g ∈ G, ∀ x, (cellDist g x : ℝ) ≤ (L : ℝ) ^ (13/20 : ℝ) → x ∈ F') →
        ∀ m : ℝ, mstar ≤ m - rateLoss h → m - rateLoss h ≤ 1 →
        let C := cellBox base s
        let Q := oddCellSet C
        let F₀ := parentIntermediateFrozen F G (h ^ (d+1))
        (G.Nonempty →
          ∀ t ∈ ({lo, hi} : Set ℝ),
            strictCountAbove (evenSquare (starIncidence Q b)
              (binaryActivation (testOccupied C F₀ sample ∪ testFree C F₀))) t =
            strictCountAbove (evenSquare (starIncidence Q b)
              (binaryActivation (testOccupied C F₀ sample))) t) →
        (∀ a : Q → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) →
          (∀ i ∈ testOccupied C F' sample, a i = 1) →
          (∀ i ∉ testOccupied C F' sample, i ∉ testFree C F' → a i = 0) →
          ∀ t ∈ testWindow h z, LocalContraction (fun i j : Q => oddDistance i.val j.val)
            (parentExceptionalColumns C G) h (oddSquare (starIncidence Q b) a)
            (commonSpace (gram (starIncidence Q b)) (testOccupied C F sample) (testFree C F))
            t (m - rateLoss h)) →
        boxTest Q b (testOccupied C F' sample) (testFree C F') L z (m - rateLoss h) ∧
        parentGap Q b (testOccupied C F' sample) (testFree C F') L z := by
  let Cvol : ℝ := (2 : ℝ)^(d-1) * 100^d
  let Γ : ℝ := (2 * (d : ℝ))^2
  obtain ⟨kc, hkc⟩ := eventually_atTop.mp eventually_glue_cost_le
  obtain ⟨ks, hks⟩ := eventually_atTop.mp (eventually_glue_commutator_lt_one d
    (C := Cvol) (Γ := Γ) (by dsimp [Cvol]; positivity) (by dsimp [Γ]; positivity) hmstar)
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (4 * Real.log (2 * (2 * (d : ℝ)) ^ 2) + Real.log 4)
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_ge_atTop kc,
    eventually_ge_atTop ks, hlog] with h hh hkc' hks' hlog
  intro L hL _ z hz
  let ρ := h ^ (d+1)
  have hhρ : h ≤ ρ := Nat.le_self_pow (by omega : d+1 ≠ 0) h
  have hρ : 4 ≤ ρ := hh.trans hhρ
  have hscale : h ^ scalePower d ≤ L := by
    rw [scalePower_eq_rho]
    exact hL
  have hα : scalePower d ≠ 0 := by unfold scalePower; positivity
  have hhL := (Nat.le_self_pow hα h).trans hscale
  have hρlog : 4 * Real.log (2 * (2 * (d : ℝ)) ^ 2) + Real.log 4 < ρ :=
    hlog.trans_le (by exact_mod_cast hhρ)
  have hz₀ : 2 * Real.exp (-((ρ : ℝ) ^ (145*d))) ≤ z := by
    have hs := twice_test_radius_lt_old_window (by omega : 2 ≤ ρ) hhρ (by omega : 0 < d)
    have hE : Real.exp (-Real.sqrt h) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    exact hs.le.trans (hE.trans hz)
  obtain ⟨lo, hi, hloT, hhiT, hloOld, hhiOld, hlo, hwidth, hloGap, hhiGap⟩ :=
    exists_parent_gap_levels hd hρ hhρ hL hz₀ hρlog
  refine ⟨lo, hi, hloT, hhiT, hloOld, hhiOld, ?_⟩
  intro base s hs hs' G hGC hG b sample F F' hFF hdiam hdiam' hfreeze m hm hm'
  dsimp only
  intro hcounts hlocal
  have hvol : ((cellBox base s).card : ℝ) ≤ Cvol * (L : ℝ)^d := by
    rw [card_cellBox base s (by omega)]
    push_cast
    have hside : (s : ℝ) ≤ 100 * (L : ℝ) := by exact_mod_cast hs'
    calc
      _ ≤ (2 : ℝ)^(d-1) * (100 * (L : ℝ))^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hside _) (by positivity)
      _ = _ := by rw [mul_pow]; dsimp [Cvol]; ring
  have hcost := hkc L (hkc'.trans hhL) G.card (exceptional_count_le_parent_pow hd (by omega) hL hG)
  have hsmall := hks L (hks'.trans hhL) (cellBox base s).card (m - rateLoss h) hvol hm
  exact parent_boxTest_of_two_counts (cellBox base s) G hGC b sample F F' hFF
    hd hρ (by omega) hhρ hL hscale hG hdiam hdiam' hfreeze
    (hmstar.le.trans hm) hm' hloOld hhiOld hlo hwidth hloGap hhiGap hsmall hcost hcounts hlocal

end QuantumPercolation.Finite
