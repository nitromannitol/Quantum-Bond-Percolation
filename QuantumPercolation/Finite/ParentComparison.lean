import QuantumPercolation.Finite.ParentComparisonCore
import QuantumPercolation.TestedParent

/-! The comparison after Lemma 6.1 on the actual child-test geometry, uniformly over all eligible
large scales, shapes, sampled records and continuous completions. -/
namespace QuantumPercolation.Finite
open LatticeProb Matrix Module.End Filter
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ}

/-- The sampled complementary gap alone gives the factor-two inverse
bound for every completion of the final frozen record. No count agreement
is required. The old contraction is obtained from the actual good children,
and the rounded newly frozen radius absorbs the parent volume uniformly. -/
theorem eventually_parent_comparison_of_sample_gap (hd : 2 ≤ d) {mstar : ℝ}
    (hmstar : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, h ^ scalePower d ≤ L →
      ∀ (base : Site d) (s : ℕ), L ≤ s → s ≤ 100*L →
      ∀ (G : Finset (CellIndex d)), G ⊆ cellBox base s →
      ∀ (shape : CellIndex d → Star d) (sample : CellIndex d → Bool)
        (F F' : Set (CellIndex d)), F ⊆ F' → diameterBound F h →
      (∀ g ∈ G, ∀ x, (cellDist g x : ℝ) ≤ (L : ℝ)^(13/20:ℝ) → x ∈ F') →
      ∀ z m : ℝ, mstar ≤ m-rateLoss h → m ≤ 1 →
      let C := cellBox base s
      let Q := oddCellSet C
      let B := starIncidence Q (fun i => shape ((cellEquiv d).symm i))
      let V := commonSpace (gram B) (testOccupied C F' sample) (testFree C F')
      let aS := activationValues Q (fun i => sample ((cellEquiv d).symm i))
      (∀ i ∈ C, i ∈ badSiteUnion (scaleChildBox h) (failedActivationTest shape h z m F sample) →
        i ∈ G) →
      (∀ t (v : EuclideanSpace ℝ Q), v ∈ Vᗮ → v ≠ 0 →
        (oddSquare B aS).toEuclideanLin v = t • v → Real.exp (-Real.sqrt L) < |t-z|) →
      ∀ a : Q → ℝ, (∀ i, a i ∈ Set.Icc (0:ℝ) 1) →
        (∀ i ∈ testOccupied C F' sample, a i = 1) →
        (∀ i ∉ testOccupied C F' sample, i ∉ testFree C F' → a i = 0) →
        ∃ M : Matrix Q Q ℝ, IsProjectedInverse V (z • (1 : Matrix Q Q ℝ) - oddSquare B a) M ∧
          ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 * Real.exp (Real.sqrt L) ∧
          ∀ i j, |M i j| ≤ 2 * Real.exp (Real.sqrt L) := by
  let Cvol : ℝ := (2:ℝ)^(d-1) * 100^d
  let Γ : ℝ := (2*(d:ℝ))^2
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (eventually_remote_floor_residual_le_half_gap d (C := Cvol*Γ)
      (by dsimp [Cvol,Γ]; positivity) hmstar)
  filter_upwards [eventually_actual_contraction (show 0 < d by omega),eventually_ge_atTop k]
    with h hc hh
  intro L hl base s hs hs' G hGC shape sample F F' hFF hdiam hfreeze z m hrate hm
    C Q B V aS hG hgap a ha haO haA
  have hhL : h ≤ L := (Nat.le_self_pow (show scalePower d ≠ 0 by unfold scalePower; positivity) h).trans hl
  have hvol : (Q.card:ℝ) ≤ Cvol * (L:ℝ)^d := by
    change ((oddCellSet (cellBox base s)).card:ℝ) ≤ _
    rw [card_oddCellSet,card_cellBox base s (by omega)]
    push_cast
    have hside : (s:ℝ) ≤ 100*(L:ℝ) := by exact_mod_cast hs'
    calc
      _ ≤ (2:ℝ)^(d-1) * (100*(L:ℝ))^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hside _) (by positivity)
      _ = _ := by rw [mul_pow]; dsimp [Cvol]; ring
  have hExp : Real.exp (-(m-rateLoss h) * (⌊(L:ℝ)^(13/20:ℝ)⌋₊:ℝ)) ≤
      Real.exp (-mstar * (⌊(L:ℝ)^(13/20:ℝ)⌋₊:ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Nat.cast_nonneg _)
  have hsmall : (Q.card:ℝ) * Γ *
      Real.exp (-(m-rateLoss h) * (⌊(L:ℝ)^(13/20:ℝ)⌋₊:ℝ)) ≤ Real.exp (-Real.sqrt L)/2 := by
    calc
      _ ≤ (Cvol*(L:ℝ)^d)*Γ * Real.exp (-mstar*(⌊(L:ℝ)^(13/20:ℝ)⌋₊:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hvol (by dsimp [Γ]; positivity)) hExp
          (Real.exp_pos _).le (by dsimp [Cvol,Γ]; positivity)
      _ = (Cvol*Γ)*(L:ℝ)^d * Real.exp (-mstar*(⌊(L:ℝ)^(13/20:ℝ)⌋₊:ℝ)) := by ring
      _ ≤ _ := hk L (hh.trans hhL)
  exact parent_comparison_of_contraction C G hGC (fun i => shape ((cellEquiv d).symm i))
    sample F F' hFF hhL (hmstar.le.trans hrate) hfreeze hsmall hgap a ha haO haA
    (hc base s (hhL.trans hs) F F' hFF hdiam shape sample G z m hm (by linarith) hG a ha haO haA)

end
end QuantumPercolation.Finite
