import QuantumPercolation.StopCount
import QuantumPercolation.Probability.ConditionalForcedSites

/-! Apply the deterministic stopping comparison of Section 5.3 to the actual
forced-word counts used in Lemma 5.1. -/

open Matrix

namespace QuantumPercolation

open Finite FiniteLaw

variable {e ι G : Type} [Fintype e] [Fintype ι] [DecidableEq e] [DecidableEq ι]
  [Fintype G] [DecidableEq G]

/-- The strict restored count with binary activation parameters. -/
noncomputable def restoredBitCount (B : Matrix e ι ℝ) (R : Matrix e G ℝ) (t : ℝ) (b : ι → Bool) : ℕ :=
  strictCountAbove (evenSquare B (bitActivation ∘ b) + R * R.transpose) t

omit [DecidableEq G] in
theorem restoredBitCount_mono (B : Matrix e ι ℝ) (R : Matrix e G ℝ) (t : ℝ) :
    Monotone (restoredBitCount B R t) := by
  intro a b hab
  apply strictCountAbove_mono_of_quadratic_le
  intro v
  have ha : (bitActivation ∘ a) ≤ bitActivation ∘ b := by
    intro i
    have hi := hab i
    cases ha : a i <;> cases hb : b i <;> simp [bitActivation, ha, hb] at hi ⊢
    exact False.elim ((show ¬ true ≤ false by decide) hi)
  have hq : (evenSquare B (bitActivation ∘ a)).toQuadraticForm' v ≤
      (evenSquare B (bitActivation ∘ b)).toQuadraticForm' v := by
    rw [evenSquare_quadratic_apply, evenSquare_quadratic_apply]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
  simp only [matrixQuadratic_apply, Matrix.add_mulVec, dotProduct_add] at hq ⊢
  exact add_le_add hq le_rfl

omit [DecidableEq G] in
theorem countAfterStrip_restoredBitCount (B : Matrix e ι ℝ) (R : Matrix e G ℝ) (t : ℝ)
    (old strip : Finset ι) (hdisj : Disjoint old strip) (sample : ι → Bool)
    {n : ℕ} (order : Fin n ≃ strip) (word : Word Bool n) (tail : Bool) :
    countAfterStrip (restoredBitCount B R t) old strip sample order word tail =
      strictCountAbove (evenSquare B (wordActivation old strip sample order word tail) + R * R.transpose) t := by
  unfold countAfterStrip restoredBitCount
  congr 3
  funext i
  by_cases ho : i ∈ old
  · have hs : i ∉ strip := Finset.disjoint_left.mp hdisj ho
    simp [fillFree, revealStrip, wordActivation, ho, hs]
  · by_cases hs : i ∈ strip
    · cases hw : wordEquivFin Bool n word (order.symm ⟨i, hs⟩) <;>
        simp [fillFree, revealStrip, wordActivation, ho, hs, hw]
    · simp [fillFree, wordActivation, ho, hs]

/-- At a successful stopping history, the exact count inequality for
the two forced outputs follows from the deterministic Schur comparison.
All geometric and residue inputs are those of `stop_count`. -/
theorem countAfterStrip_order_at_stop
    {B : Matrix e ι ℝ} (R : Matrix e G ℝ) {t A Γ δ : ℝ}
    {E F U : Finset ι} {Q W : ι → Finset ι} {a a' : ι → ℝ}
    (old strip : Finset ι) (hdisj : Disjoint old strip) (sample : ι → Bool)
    {n : ℕ} (order : Fin n ≃ strip) (offer : Offer) (raw : Word (Bool × Bool) n)
    {M T : Finset ι} (hMword : M = wordMarkedSites strip order offer raw)
    (hTword : T = Finset.univ \ (old ∪ strip))
    (ha'word : a' = wordActivation old strip sample order (forcedWord offer false n raw) true)
    (hl : ∀ b : ι → ℝ, (∀ i, b i ∈ Set.Icc (0 : ℝ) 1) → (∀ i ∉ E, b i = a i) →
      FreeSiteBound (gram B) t A Γ δ E F Q W b)
    (hK : ∀ i j, 0 ≤ gram B i j) (hΓ : 0 < Γ)
    (hrow : ∀ i, ∑ j, gram B i j ≤ Γ)
    (hnear : ∀ x ∈ E, ∀ i ∈ Q x, ∀ j, gram B i j ≠ 0 → j ∈ W x)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hE : ∀ i ∉ F, a i ≠ 0 → i ∈ E) (hd : ∀ i ∉ U ∪ M, a' i = a i)
    (hunit : IsUnit (background B t a)) (htu : T ⊆ U)
    (hη : 144*T.card*A^4*δ < 1)
    (hA : 1 ≤ A) (hδ : 0 < δ) (hs : δ ≤ 1/2) (hsmall : 12*A^2*Real.sqrt δ ≤ 1)
    (hD : U ∪ M ⊆ E) (hM : ∀ x ∈ M, Disjoint U (W x))
    (hU : ∀ x ∈ T, ∀ i ∈ W x, i ∈ E → i ∈ U)
    (hR : ∀ x ∈ T, ∀ i ∈ Q x, ∀ j, (B.transpose * R) i j = 0)
    (hchoice : chooseLayerField (schurField B t R a).mulVecLin U M hδ = none) :
    countAfterStrip (restoredBitCount B R t) old strip sample order (forcedWord offer false n raw) true ≤
      countAfterStrip (restoredBitCount B R t) old strip sample order (forcedWord offer true n raw) false := by
  have ha' : ∀ i, a' i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ha'word]
    exact wordActivation_mem_Icc _ _ _ _ _ _
  have hmark : ∀ i ∈ M, a' i = 0 := by
    rw [hMword, ha'word]
    exact fun _ hi => wordActivation_mark_zero old strip hdisj sample order offer raw hi
  have htail : ∀ i ∈ T, a' i = 1 := by
    rw [hTword, ha'word]
    exact fun _ hi => wordActivation_tail_one _ _ _ _ _ hi
  have hstop := (chooseLayerField_none_iff (schurField B t R a).mulVecLin U M hδ).mp hchoice
  have h := stop_count R hl hK hΓ hrow hnear ha ha' hE hd hunit hmark htail htu
    hη hA hδ hs hsmall hD hM hU hR hstop
  rw [ha'word, hMword, hTword, activationPath_forcedWords old strip hdisj sample order offer raw] at h
  simpa only [countAfterStrip_restoredBitCount B R t old strip hdisj sample order] using h

end QuantumPercolation
