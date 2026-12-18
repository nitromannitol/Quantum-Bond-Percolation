import QuantumPercolation.Finite.ParentCompletion
import QuantumPercolation.Finite.ParentRadius
import QuantumPercolation.Finite.ContractionEigen

/-! The comparison after Lemma 6.1: the sampled complementary gap controls every real completion
compatible with the enlarged frozen record, using the old contraction. -/
namespace QuantumPercolation.Finite
open Matrix Module.End LatticeProb
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ}

/-- Core comparison on an actual parent box. The radial estimate for
competing eigenvectors follows directly from the old child contraction. -/
theorem parent_comparison_of_contraction
    (C G : Finset (CellIndex d)) (hGC : G ⊆ C) (b : StarPatterns d)
    (sample : CellIndex d → Bool) (F F' : Set (CellIndex d)) (hFF : F ⊆ F')
    {h L : ℕ} (hhL : h ≤ L) {m z : ℝ} (hm : 0 ≤ m)
    (hfreeze : ∀ g ∈ G, ∀ x, (cellDist g x : ℝ) ≤ (L : ℝ)^(13/20:ℝ) → x ∈ F')
    (hsmall : ((oddCellSet C).card : ℝ) * (2*(d:ℝ))^2 *
      Real.exp (-m * (⌊(L:ℝ)^(13/20:ℝ)⌋₊ : ℝ)) ≤ Real.exp (-Real.sqrt L)/2) :
    let Q := oddCellSet C
    let B := starIncidence Q b
    let U := commonSpace (gram B) (testOccupied C F sample) (testFree C F)
    let V := commonSpace (gram B) (testOccupied C F' sample) (testFree C F')
    let aS := activationValues Q (fun i => sample ((cellEquiv d).symm i))
    (∀ t (v : EuclideanSpace ℝ Q), v ∈ Vᗮ → v ≠ 0 →
      (oddSquare B aS).toEuclideanLin v = t • v → Real.exp (-Real.sqrt L) < |t-z|) →
    ∀ a : Q → ℝ, (∀ i, a i ∈ Set.Icc (0:ℝ) 1) →
      (∀ i ∈ testOccupied C F' sample, a i = 1) →
      (∀ i ∉ testOccupied C F' sample, i ∉ testFree C F' → a i = 0) →
      (∀ t ∈ testWindow h z, LocalContraction (fun i j : Q => oddDistance i.val j.val)
        (parentExceptionalColumns C G) h (oddSquare B a) U t m) →
      ∃ M : Matrix Q Q ℝ, IsProjectedInverse V (z • (1 : Matrix Q Q ℝ) - oddSquare B a) M ∧
        ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 * Real.exp (Real.sqrt L) ∧
        ∀ i j, |M i j| ≤ 2 * Real.exp (Real.sqrt L) := by
  dsimp only
  intro hgap a ha haO haA hlocal
  let Q := oddCellSet C
  let B := starIncidence Q b
  let O := testOccupied C F sample
  let A := testFree C F
  let O' := testOccupied C F' sample
  let A' := testFree C F'
  let U := commonSpace (gram B) O A
  let V := commonSpace (gram B) O' A'
  let aS := activationValues Q (fun i => sample ((cellEquiv d).symm i))
  let GQ := parentExceptionalColumns C G
  let g := Real.exp (-Real.sqrt L)
  have hg : 0 < g := Real.exp_pos _
  have hUV : U ≤ V := by
    obtain ⟨hO,hA,hOA⟩ := test_sets_nested C hFF sample
    exact commonSpace_le_commonSpace_of_freeze hO hA hOA
  have hcompat := test_compatible_of_subset C hFF sample a haO haA
  have hV := oddSquare_preserves_orthogonal_commonSpace B haO haA
  have hwin (t : ℝ) (ht : |t-z| < g) : t ∈ testWindow h z := by
    have he : g ≤ Real.exp (-Real.sqrt h) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (Real.sqrt_le_sqrt (by exact_mod_cast hhL))
    rw [abs_lt] at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  by_cases hG : G.Nonempty
  · have hS (i : Q) : aS i ∈ Set.Icc (0:ℝ) 1 := by
      unfold aS activationValues
      split <;> norm_num
    have hSO (i : Q) (hi : i ∈ O') : aS i = 1 := if_pos hi.2
    have hSA (i : Q) (hi : i ∉ O') (hj : i ∉ A') : aS i = 0 := by
      apply if_neg
      intro h
      exact hi ⟨not_not.mp hj,h⟩
    have hG' : (oddCellSet G).Nonempty := hG.map
    have hagree (i : Q) (hi : (oddDistanceTo (oddCellSet G) hG' i.val:ℝ) ≤ (L:ℝ)^(13/20:ℝ)) :
        aS i = a i := by
      obtain ⟨c,hc,hc'⟩ := parentRadius_attained hG i.val
      have hcF : (cellEquiv d).symm i.val ∈ F' := hfreeze c hc _ (hc' ▸ hi)
      by_cases hb : sample ((cellEquiv d).symm i.val) = true
      · exact (hSO i ⟨hcF,hb⟩).trans (haO i ⟨hcF,hb⟩).symm
      · have hno : i ∉ O' := fun h => hb h.2
        have hnf : i ∉ A' := fun h => h hcF
        exact (hSA i hno hnf).trans (haA i hno hnf).symm
    have hGQ (i : Q) (hi : i ∈ GQ) : i.val ∈ oddCellSet G :=
      Finset.mem_map.mpr ⟨(cellEquiv d).symm i.val, (mem_parentExceptionalColumns C G i).mp hi,
        (cellEquiv d).apply_symm_apply i.val⟩
    let hSym := (oddSquare_isSymmetric B aS).restrict_invariant
      (oddSquare_preserves_orthogonal_commonSpace B hSO hSA)
    have hgap' (i : Fin (Module.finrank ℝ Vᗮ)) :
        g ≤ |hSym.eigenvalues (rfl : Module.finrank ℝ Vᗮ = Module.finrank ℝ Vᗮ) i-z| := by
      let v := hSym.eigenvectorBasis (rfl : Module.finrank ℝ Vᗮ = Module.finrank ℝ Vᗮ) i
      have hn : ‖v‖ = 1 := (hSym.eigenvectorBasis rfl).orthonormal.1 i
      have hv : (v : EuclideanSpace ℝ Q) ≠ 0 := by
        intro h
        have he : v = 0 := Subtype.ext h
        rw [he,norm_zero] at hn
        norm_num at hn
      exact (hgap _ _ v.property hv (congrArg Subtype.val (hSym.apply_eigenvectorBasis rfl i))).le
    apply parent_completion_inverse_of_sample_gap Q b (oddCellSet G) hG' L hm
      hS ha hSO haO hSA haA hagree hsmall hgap'
    intro t v ht hv hn j
    exact abs_oddEigenvector_le_of_contraction Q (oddSquare B a) U V hUV hV
      GQ (oddCellSet G) hG' hGQ h t m (hlocal t (hwin t (ht.trans (by linarith)))) v hv hn j
  · have hGe : GQ = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [show GQ.card = G.card from card_parentExceptionalColumns hGC]
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hG)
    have hsub : spectralSubspace (oddSquare B a).toEuclideanLin (testWindow h z) ≤ V :=
      (spectralSubspace_le_of_contraction_empty (oddSquare B a) U
        (oddSquare_preserves_commonSpace B hcompat.1 hcompat.2)
        (oddSquare_preserves_orthogonal_commonSpace B hcompat.1 hcompat.2)
        (fun i j : Q => oddDistance i.val j.val) h m (testWindow h z)
        (fun t ht => by simpa only [← hGe] using hlocal t ht)).trans hUV
    obtain ⟨M,hM,hn,he⟩ := exists_projectedInverseMatrix_of_window (oddSquare B a)
      (oddSquare_isSymmetric B a) V (oddSquare_preserves_commonSpace B haO haA) hV
      hsub (z := z) (t := z) (r := g) hg (by rw [sub_self,abs_zero]; exact (half_pos hg).le) hwin
    have hnorm : (g/2)⁻¹ = 2 * Real.exp (Real.sqrt L) := by
      rw [inv_div, div_eq_mul_inv, show g = Real.exp (-Real.sqrt L) from rfl,
        ← Real.exp_neg, neg_neg]
    exact ⟨M,hM,hnorm ▸ hn,fun i j => hnorm ▸ he i j⟩

end
end QuantumPercolation.Finite
