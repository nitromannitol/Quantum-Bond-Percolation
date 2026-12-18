import QuantumPercolation.ActualContraction
import QuantumPercolation.Finite.ParentUniform

/-! Deterministic parent step using the realized child failures and two count equalities. -/

namespace QuantumPercolation
open LatticeProb Finite Filter Relation
variable {d : ℕ}

def countsMatch (C : Finset (CellIndex d)) (b : StarPatterns d)
    (F : Set (CellIndex d)) (sample : CellIndex d → Bool) (t : ℝ) : Prop :=
  let B := starIncidence (oddCellSet C) b
  strictCountAbove (evenSquare B (binaryActivation (testOccupied C F sample ∪ testFree C F))) t =
    strictCountAbove (evenSquare B (binaryActivation (testOccupied C F sample))) t

def diameterBound (F : Set (CellIndex d)) (h : ℕ) : Prop :=
  ∀ x y : F, EqvGen (FrozenStep cellDist F) x y → cellDist x.val y.val ≤ ⌊(h:ℝ)^(4/5:ℝ)⌋₊

theorem eventually_tested_parent (hd : 2 ≤ d) {mstar : ℝ} (hmstar : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, h ^ scalePower d ≤ L → L ≤ 2 * h ^ scalePower d →
      ∀ z : ℝ, 1 ≤ z →
      ∃ lo hi : ℝ, Transcendental ℚ lo ∧ Transcendental ℚ hi ∧
        lo ∈ testWindow h z ∧ hi ∈ testWindow h z ∧
        ∀ (base : Site d) (s : ℕ), L ≤ s → s ≤ 100*L →
        ∀ (G : Finset (CellIndex d)), G ⊆ cellBox base s → G.card ≤ (h ^ (d+1)) ^ 16 →
        ∀ (shape : CellIndex d → Star d) (sample : CellIndex d → Bool)
          (F F' : Set (CellIndex d)), F ⊆ F' → diameterBound F h → diameterBound F' L →
        (∀ g ∈ G, ∀ x, (cellDist g x : ℝ) ≤ (L : ℝ) ^ (13/20 : ℝ) → x ∈ F') →
        ∀ m : ℝ, mstar ≤ m - rateLoss h → m ≤ 1 →
        let C := cellBox base s
        let B := fun i => shape ((cellEquiv d).symm i)
        let V := badSiteUnion (scaleChildBox h) (failedActivationTest shape h z m F sample)
        (∀ i ∈ C, i ∈ V → i ∈ G) →
        (G.Nonempty → ∀ t ∈ ({lo,hi} : Set ℝ),
          countsMatch C B (parentIntermediateFrozen F G (h^(d+1))) sample t) →
        boxTest (oddCellSet C) B (testOccupied C F' sample) (testFree C F') L z
          (m - rateLoss h) ∧
        parentGap (oddCellSet C) B (testOccupied C F' sample) (testFree C F') L z := by
  filter_upwards [eventually_actual_contraction (show 0 < d by omega),
    eventually_parent_boxTest_of_two_counts d hd hmstar] with h hc hp
  intro L hl hu z hz
  have hh : h ≤ L := (Nat.le_self_pow (show scalePower d ≠ 0 by
    unfold scalePower; positivity) h).trans hl
  rw [scalePower_eq_rho] at hl hu
  obtain ⟨lo,hi,ho,hi',hlo,hhi,ht⟩ := hp L hl hu z hz
  refine ⟨lo,hi,ho,hi',hlo,hhi,?_⟩
  intro c s hs hs' G hG hn shape sample F F' hFF hd₀ hd₁ hball m hrate hm C B V hv hcounts
  exact ht c s hs hs' G hG hn B sample F F' hFF hd₀ hd₁ hball m hrate
    ((sub_le_self _ (rateLoss_nonneg _)).trans hm) hcounts
    (hc c s (hh.trans hs) F F' hFF hd₀ shape sample G z m hm (by linarith) hv)

end QuantumPercolation
