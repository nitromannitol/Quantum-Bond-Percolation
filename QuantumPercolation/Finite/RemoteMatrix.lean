import QuantumPercolation.Finite.WindowMatrix
import QuantumPercolation.Finite.OddDistanceTo

/-! The actual projected matrix form of the separate deterministic
comparison after Lemma 6.1. -/

namespace QuantumPercolation.Finite

open Matrix Module.End
open scoped InnerProductSpace

variable {d : ℕ}

/-- The sampled gap and remote decay on the competing eigenvectors
give a projected inverse matrix at the target for each completion. -/
theorem exists_star_projectedInverseMatrix_of_remote_completion
    (Q : Finset (OddSite d)) (b : StarPatterns d)
    (G : Finset (OddSite d)) (hG : G.Nonempty) (R : ℕ)
    {O A : Set Q} {sample a : Q → ℝ}
    (hS : ∀ i, sample i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hSO : ∀ i ∈ O, sample i = 1) (haO : ∀ i ∈ O, a i = 1)
    (hSA : ∀ i ∉ O, i ∉ A → sample i = 0) (haA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hagree : ∀ i : Q, oddDistanceTo G hG i.val < R → sample i = a i)
    {z g δ : ℝ} (hg : 0 < g) (hδ : 0 ≤ δ)
    (hsmall : (Q.card : ℝ) * (2 * (d : ℝ)) ^ 2 * δ ≤ g / 2) :
    let B := starIncidence Q b
    let U := commonSpace (gram B) O A
    let T := (oddSquare B a).toEuclideanLin.restrict
      (oddSquare_preserves_orthogonal_commonSpace B haO haA)
    let hSym := (oddSquare_isSymmetric B sample).restrict_invariant
      (oddSquare_preserves_orthogonal_commonSpace B hSO hSA)
    (∀ i, g ≤ |hSym.eigenvalues (rfl : Module.finrank ℝ Uᗮ = Module.finrank ℝ Uᗮ) i - z|) →
    (∀ t (v : Uᗮ), |t - z| < g / 2 → v ∈ eigenspace T t → ‖v‖ = 1 →
      ∀ j : Q, R - 1 ≤ oddDistanceTo G hG j.val → |(v : EuclideanSpace ℝ Q) j| ≤ δ) →
    ∃ M : Matrix Q Q ℝ, IsProjectedInverse U (z • (1 : Matrix Q Q ℝ) - oddSquare B a) M ∧
      ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ (g / 2)⁻¹ ∧
      ∀ i j, |M i j| ≤ (g / 2)⁻¹ := by
  dsimp only
  intro hgap hdecay
  let B := starIncidence Q b
  let U := commonSpace (gram B) O A
  have hchange : ∀ i : Q, sample i ≠ a i → R ≤ oddDistanceTo G hG i.val :=
    fun i hi => le_of_not_gt (fun h => hi (hagree i h))
  have hrow : ∀ i, ∑ j, gram B i j ≤ (2 * (d : ℝ)) ^ 2 := starGram_row_sum_le Q b
  have hsmall' : (Fintype.card Q : ℝ) * (2 * (d : ℝ)) ^ 2 * δ ≤ g / 2 := by
    simpa only [Fintype.card_coe] using hsmall
  obtain ⟨e, he, hn⟩ := exists_shift_inverse_norm_le_of_remote_completion_near
    B (starIncidence_nonneg Q b) hrow (fun i => (hS i).2) (fun i => (ha i).2)
    hSO haO hSA haA (fun i => oddDistanceTo G hG i.val) R hchange
    (fun i j => oddDistanceTo_le_add_one_of_starGram_ne_zero Q b hG)
    (z := z) hδ hg hsmall' hgap hdecay
  obtain ⟨M, hm, hnorm, hentry⟩ := exists_projectedInverseMatrix_of_shift_equiv
    (oddSquare B a) U (oddSquare_preserves_commonSpace B haO haA)
    (oddSquare_preserves_orthogonal_commonSpace B haO haA) z e he
  exact ⟨M, hm, hnorm.trans hn, fun i j => (hentry i j).trans hn⟩

end QuantumPercolation.Finite
