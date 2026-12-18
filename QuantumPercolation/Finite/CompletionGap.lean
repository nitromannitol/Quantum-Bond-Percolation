import QuantumPercolation.Finite.CompletionComparison
import QuantumPercolation.Finite.Common

/-! The deterministic comparison after Lemma 6.1 on the common complementary space of two
completions. -/

namespace QuantumPercolation.Finite

open Matrix LinearMap Module.End

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq o]

/-- The odd matrix is symmetric for all weights. -/
theorem oddSquare_isSymmetric (B : Matrix e o ℝ) (a : o → ℝ) :
    (oddSquare B a).toEuclideanLin.IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  rw [oddSquare_eq_transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- A gap for the sample on the common orthogonal complement yields an
inverse for every completion at the same energy. The changes must be
remote, and only the competing unit eigenvectors within the candidate gap need the coordinate
decay hypothesis. -/
theorem exists_shift_inverse_norm_le_of_remote_completion_near
    (B : Matrix e o ℝ) (hB : ∀ y i, 0 ≤ B y i) {Γ : ℝ}
    (hrow : ∀ i, ∑ j, gram B i j ≤ Γ)
    {O A : Set o} {sample a : o → ℝ}
    (hS : ∀ i, sample i ≤ 1) (ha : ∀ i, a i ≤ 1)
    (hSO : ∀ i ∈ O, sample i = 1) (haO : ∀ i ∈ O, a i = 1)
    (hSA : ∀ i ∉ O, i ∉ A → sample i = 0) (haA : ∀ i ∉ O, i ∉ A → a i = 0)
    (r : o → ℕ) (R : ℕ) (hchange : ∀ i, sample i ≠ a i → R ≤ r i)
    (hrange : ∀ i j, gram B i j ≠ 0 → r i ≤ r j + 1)
    {δ z g : ℝ} (hδ : 0 ≤ δ) (hg : 0 < g)
    (hsmall : (Fintype.card o : ℝ) * Γ * δ ≤ g / 2) :
    let U := commonSpace (gram B) O A
    let T := (oddSquare B a).toEuclideanLin.restrict
      (oddSquare_preserves_orthogonal_commonSpace B haO haA)
    let hSsym := (oddSquare_isSymmetric B sample).restrict_invariant
      (oddSquare_preserves_orthogonal_commonSpace B hSO hSA)
    (∀ i, g ≤ |hSsym.eigenvalues (rfl : Module.finrank ℝ Uᗮ = Module.finrank ℝ Uᗮ) i - z|) →
    (∀ t (v : Uᗮ), |t - z| < g / 2 → v ∈ eigenspace T t → ‖v‖ = 1 →
      ∀ j, R - 1 ≤ r j → |(v : EuclideanSpace ℝ o) j| ≤ δ) →
    ∃ e : Uᗮ ≃ₗ[ℝ] Uᗮ, e.toLinearMap = z • LinearMap.id - T ∧
      ‖e.symm.toLinearMap.toContinuousLinearMap‖ ≤ (g / 2)⁻¹ := by
  dsimp only
  intro hgap hdecay
  have hTsym := (oddSquare_isSymmetric B a).restrict_invariant
    (oddSquare_preserves_orthogonal_commonSpace B haO haA)
  have hSsym := (oddSquare_isSymmetric B sample).restrict_invariant
    (oddSquare_preserves_orthogonal_commonSpace B hSO hSA)
  have hcomp := exists_shift_inverse_norm_le_of_comparison_near hSsym hTsym
    (z := z) (r := g) (δ := g / 2) hg.le (half_lt_self hg) hgap
  rw [sub_half] at hcomp
  apply hcomp
  intro t v ht hv hu
  change ‖(oddSquare B sample).toEuclideanLin (v : EuclideanSpace ℝ o) -
    (oddSquare B a).toEuclideanLin (v : EuclideanSpace ℝ o)‖ ≤ g / 2
  exact (norm_oddSquare_sub_apply_le_of_remote B hB hrow hS ha r R hchange hrange hδ
    (hdecay t v ht hv hu)).trans hsmall

/-- A gap for the sample on the common orthogonal complement yields an
inverse for every completion at the same energy. The changes must be
remote, and only the competing unit eigenvectors need the coordinate
decay hypothesis. -/
theorem exists_shift_inverse_norm_le_of_remote_completion
    (B : Matrix e o ℝ) (hB : ∀ y i, 0 ≤ B y i) {Γ : ℝ}
    (hrow : ∀ i, ∑ j, gram B i j ≤ Γ)
    {O A : Set o} {sample a : o → ℝ}
    (hS : ∀ i, sample i ≤ 1) (ha : ∀ i, a i ≤ 1)
    (hSO : ∀ i ∈ O, sample i = 1) (haO : ∀ i ∈ O, a i = 1)
    (hSA : ∀ i ∉ O, i ∉ A → sample i = 0) (haA : ∀ i ∉ O, i ∉ A → a i = 0)
    (r : o → ℕ) (R : ℕ) (hchange : ∀ i, sample i ≠ a i → R ≤ r i)
    (hrange : ∀ i j, gram B i j ≠ 0 → r i ≤ r j + 1)
    {δ z g : ℝ} (hδ : 0 ≤ δ) (hg : 0 < g)
    (hsmall : (Fintype.card o : ℝ) * Γ * δ ≤ g / 2) :
    let U := commonSpace (gram B) O A
    let T := (oddSquare B a).toEuclideanLin.restrict
      (oddSquare_preserves_orthogonal_commonSpace B haO haA)
    let hSsym := (oddSquare_isSymmetric B sample).restrict_invariant
      (oddSquare_preserves_orthogonal_commonSpace B hSO hSA)
    (∀ i, g ≤ |hSsym.eigenvalues (rfl : Module.finrank ℝ Uᗮ = Module.finrank ℝ Uᗮ) i - z|) →
    (∀ t (v : Uᗮ), v ∈ eigenspace T t → ‖v‖ = 1 →
      ∀ j, R - 1 ≤ r j → |(v : EuclideanSpace ℝ o) j| ≤ δ) →
    ∃ e : Uᗮ ≃ₗ[ℝ] Uᗮ, e.toLinearMap = z • LinearMap.id - T ∧
      ‖e.symm.toLinearMap.toContinuousLinearMap‖ ≤ (g / 2)⁻¹ := by
  dsimp only
  intro hgap hdecay
  exact exists_shift_inverse_norm_le_of_remote_completion_near B hB hrow hS ha hSO haO hSA haA
    r R hchange hrange hδ hg hsmall hgap (fun t v _ => hdecay t v)

end QuantumPercolation.Finite
