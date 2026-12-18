import QuantumPercolation.Finite.ParentTestSets
import QuantumPercolation.Finite.ConcreteGap
import QuantumPercolation.Finite.ParentScaleArithmetic
import QuantumPercolation.Finite.GlueBox
import QuantumPercolation.Finite.ContractionEigen

/-! Complete deterministic implication of Lemma 6.1 and Section 7 on the actual parent
box test and the sampled intermediate frozen record. -/

namespace QuantumPercolation.Finite

open Matrix Relation Module.End
open scoped InnerProductSpace

variable {d : ℕ}

/-- The estimates of Lemma 6.1 for every real completion on the same new complement. -/
def parentGap (Q : Finset (OddSite d)) (b : StarPatterns d)
    (O A : Set Q) (L : ℕ) (z : ℝ) : Prop :=
  let B := starIncidence Q b
  let U := commonSpace (gram B) O A
  ∀ a : Q → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) →
    ∀ hO : ∀ i ∈ O, a i = 1, ∀ hA : ∀ i ∉ O, i ∉ A → a i = 0,
    let D := oddSquare B a
    let T := D.toEuclideanLin.restrict (oddSquare_preserves_orthogonal_commonSpace B hO hA)
    (∀ t : ℝ, HasEigenvalue T t → 2 * Real.exp (-Real.sqrt L) < |t-z|) ∧
    ∀ t ∈ testWindow L z, ∃ R : Matrix Q Q ℝ,
      IsProjectedInverse U (t • (1 : Matrix Q Q ℝ) - D) R ∧
      ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.exp (Real.sqrt L) ∧
      ∀ i j, |R i j| ≤ Real.exp (Real.sqrt L)

/-- The two tested ideal counts on the actual intermediate frozen
record, together with the old local contraction, imply the new box
test. No count event is required in the empty-exceptional-set branch. -/
theorem parent_boxTest_of_two_counts
    (C G : Finset (CellIndex d)) (hGC : G ⊆ C) (b : StarPatterns d)
    (sample : CellIndex d → Bool) (F F' : Set (CellIndex d)) (hFF : F ⊆ F')
    {h ρ L : ℕ} (hd : 2 ≤ d) (hρ : 4 ≤ ρ) (hh : 1 ≤ h) (hhρ : h ≤ ρ)
    (hL : ρ ^ (300*d) ≤ L) (hscale : h ^ scalePower d ≤ L)
    (hG : G.card ≤ ρ ^ 16)
    (hdiam : ∀ x y : F, EqvGen (FrozenStep cellDist F) x y →
      cellDist x.val y.val ≤ ⌊(h : ℝ) ^ (4 / 5 : ℝ)⌋₊)
    (hdiam' : ∀ x y : F', EqvGen (FrozenStep cellDist F') x y →
      cellDist x.val y.val ≤ ⌊(L : ℝ) ^ (4 / 5 : ℝ)⌋₊)
    (hfreeze : ∀ g ∈ G, ∀ x, (cellDist g x : ℝ) ≤ (L : ℝ) ^ (13 / 20 : ℝ) → x ∈ F')
    {lo hi z m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hloOld : lo ∈ testWindow h z) (hhiOld : hi ∈ testWindow h z)
    (hlo : 0 ≤ lo)
    (hwidth : hi - lo ≤ ((2 * (2 * (d : ℝ)) ^ 2) ^ ((ρ ^ (70*d) + 1) ^ 2))⁻¹)
    (hloGap : 2 * Real.exp (-Real.sqrt L) < z - lo)
    (hhiGap : 2 * Real.exp (-Real.sqrt L) < hi - z)
    (hsmall : Real.exp (Real.sqrt L) * Real.sqrt C.card * (2 * (d : ℝ)) ^ 2 *
      Real.exp (-m * ((parentCutRadius L : ℝ) - 1)) < 1)
    (hcost : 2 * ((G.card : ℝ) + 1) * (parentCutRadius L : ℝ) + Real.sqrt L ≤ (L : ℝ)^beta)
    (hcounts : G.Nonempty →
      let Q := oddCellSet C
      let O := testOccupied C (parentIntermediateFrozen F G ρ) sample
      let A := testFree C (parentIntermediateFrozen F G ρ)
      ∀ t ∈ ({lo, hi} : Set ℝ),
        strictCountAbove (evenSquare (starIncidence Q b) (binaryActivation (O ∪ A))) t =
          strictCountAbove (evenSquare (starIncidence Q b) (binaryActivation O)) t)
    (hlocal :
      let Q := oddCellSet C
      ∀ a : Q → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ∈ testOccupied C F' sample, a i = 1) →
      (∀ i ∉ testOccupied C F' sample, i ∉ testFree C F' → a i = 0) →
      ∀ t ∈ testWindow h z, LocalContraction (fun i j : Q => oddDistance i.val j.val)
        (parentExceptionalColumns C G) h (oddSquare (starIncidence Q b) a)
        (commonSpace (gram (starIncidence Q b)) (testOccupied C F sample) (testFree C F)) t m) :
    boxTest (oddCellSet C) b (testOccupied C F' sample) (testFree C F') L z m ∧
    parentGap (oddCellSet C) b (testOccupied C F' sample) (testFree C F') L z := by
  classical
  let Q := oddCellSet C
  let GQ := parentExceptionalColumns C G
  let R₀ : Set (CellIndex d) := {x | ∃ g ∈ G, cellDist g x < 1 + ρ ^ 59}
  let F₀ := parentIntermediateFrozen F G ρ
  let O := testOccupied C F sample
  let A := testFree C F
  let O₀ := testOccupied C F₀ sample
  let A₀ := testFree C F₀
  let O' := testOccupied C F' sample
  let A' := testFree C F'
  let B := starIncidence Q b
  let U := commonSpace (gram B) O A
  let V := commonSpace (gram B) O' A'
  let D₀ := ⌊(L : ℝ) ^ (4 / 5 : ℝ)⌋₊
  let FQ' := {i : Q | (cellEquiv d).symm i.val ∈ F'}
  have hF0F' : F₀ ⊆ F' := by
    intro x hx
    rcases hx with hx | ⟨g, hg, hx⟩
    · exact hFF hx
    · apply hfreeze g hg x
      apply le_trans _ (intermediate_radius_le_frozen_radius hd (by omega) hL)
      exact_mod_cast hx.le
  have hOold := test_sets_nested C hFF sample
  have hOmid := test_sets_nested C hF0F' sample
  have hUV : U ≤ V := commonSpace_le_commonSpace_of_freeze hOold.1 hOold.2.1 hOold.2.2
  have hDold : ⌊(h : ℝ) ^ (4 / 5 : ℝ)⌋₊ ≤ ρ := by
    have hbase : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hp : (h : ℝ) ^ (4 / 5 : ℝ) ≤ h := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase
        (by norm_num : (4 / 5 : ℝ) ≤ 1)
    exact (Nat.floor_le_of_le hp).trans hhρ
  have hD₀ : (D₀ : ℝ) ≤ (L : ℝ) ^ (4 / 5 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨hR, hhR⟩ := parent_cut_geometry hd hh hscale hD₀
  have hcardG : GQ.card = G.card := card_parentExceptionalColumns hGC
  have hsmall' : Real.exp (Real.sqrt L) * Real.sqrt Q.card * (2 * (d : ℝ)) ^ 2 *
      Real.exp (-m * ((parentCutRadius L : ℝ) - 1)) < 1 := by
    simpa only [Q, card_oddCellSet] using hsmall
  have hcost' : 2 * ((GQ.card : ℝ) + 1) * (parentCutRadius L : ℝ) + Real.sqrt L ≤ (L : ℝ)^beta := by
    rwa [hcardG]
  have hhi : lo ≤ hi := by linarith [Real.exp_pos (-Real.sqrt L)]
  have hhL : h ≤ L := by
    have hα : scalePower d ≠ 0 := by unfold scalePower; positivity
    exact (Nat.le_self_pow hα h).trans hscale
  have hwin : testWindow L z ⊆ testWindow h z := by
    have he : Real.exp (-Real.sqrt L) ≤ Real.exp (-Real.sqrt h) := by
      rw [Real.exp_le_exp]
      exact neg_le_neg (Real.sqrt_le_sqrt (by exact_mod_cast hhL))
    intro t ht
    change z - Real.exp (-Real.sqrt L) ≤ t ∧ t ≤ z + Real.exp (-Real.sqrt L) at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoc : Set.Ioc lo hi ⊆ testWindow h z := fun t ht =>
    ⟨hloOld.1.trans ht.1.le, ht.2.trans hhiOld.2⟩
  have gap : parentGap Q b O' A' L z := by
    intro a ha haO haA
    have hsub : spectralSubspace (oddSquare B a).toEuclideanLin (Set.Ioc lo hi) ≤ V := by
      by_cases hn : G.Nonempty
      · have hcompat := test_compatible_of_subset C hF0F' sample a haO haA
        have hsub₀ := spectralSubspace_starOddSquare_le_commonSpace_of_counts Q b F R₀ G
          hd hρ hDold hG hdiam
          (fun x ⟨g, hg, hx⟩ => ⟨g, hg, hx.le⟩) O₀ A₀
          (testOccupied_disjoint_testFree C F₀ sample) (fun i hi => hi.1)
          hlo hhi hwidth (hcounts hn) ha hcompat.1 hcompat.2
        exact hsub₀.trans (commonSpace_le_commonSpace_of_freeze hOmid.1 hOmid.2.1 hOmid.2.2)
      · have hGe : GQ = ∅ := Finset.card_eq_zero.mp (hcardG.trans (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)))
        have hcompat := test_compatible_of_subset C hFF sample a haO haA
        have hsubOld := spectralSubspace_le_of_contraction_empty (oddSquare B a) U
          (oddSquare_preserves_commonSpace B hcompat.1 hcompat.2)
          (oddSquare_preserves_orthogonal_commonSpace B hcompat.1 hcompat.2)
          (fun i j : Q => oddDistance i.val j.val) h m (Set.Ioc lo hi)
          (fun u hu => by simpa only [← hGe] using hlocal a ha haO haA u (hIoc hu))
        exact hsubOld.trans hUV
    exact parent_gap_and_inverse_of_window (oddSquare B a)
      (oddSquare_isSymmetric B a) V (oddSquare_preserves_commonSpace B haO haA)
      (oddSquare_preserves_orthogonal_commonSpace B haO haA) L hloGap hhiGap hsub
  refine ⟨?_,gap⟩
  refine boxTest_of_parent_norm_and_contraction Q b GQ FQ'
    hOold.1 hOold.2.1 hOold.2.2 (fun i hi => hi.1) hR hhR z m hm hm'
    (parent_frozenLabel_diameter C F' hdiam') hsmall' hcost'
    (fun a ha haO haA t ht => hlocal a ha haO haA t (hwin ht)) ?_
  intro a ha haO haA t ht
  have hinv := (gap a ha haO haA).2
  obtain ⟨S, hS, hn, _⟩ := hinv t ht
  exact ⟨S, hS, hn⟩

end QuantumPercolation.Finite
