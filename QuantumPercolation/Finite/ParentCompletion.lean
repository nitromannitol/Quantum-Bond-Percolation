import QuantumPercolation.Finite.RemoteMatrix
import QuantumPercolation.Finite.CompletionFloor

/-! The comparison after Lemma 6.1 for the newly frozen closed balls of radius (L^{13/20}). -/

namespace QuantumPercolation.Finite

open Matrix Module.End
open scoped InnerProductSpace

variable {d : ℕ}

/-- For the actual closed frozen balls it suffices to know the sample
gap at the target and the radial eigenvector decay for energies in
the candidate gap. The result has the factor two of the comparison after Lemma 6.1. -/
theorem parent_completion_inverse_of_sample_gap
    (Q : Finset (OddSite d)) (b : StarPatterns d)
    (G : Finset (OddSite d)) (hG : G.Nonempty) (L : ℕ) {m z : ℝ} (hm : 0 ≤ m)
    {O A : Set Q} {sample a : Q → ℝ}
    (hS : ∀ i, sample i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hSO : ∀ i ∈ O, sample i = 1) (haO : ∀ i ∈ O, a i = 1)
    (hSA : ∀ i ∉ O, i ∉ A → sample i = 0) (haA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hagree : ∀ i : Q, (oddDistanceTo G hG i.val : ℝ) ≤ (L : ℝ) ^ (13 / 20 : ℝ) →
      sample i = a i)
    (hsmall : (Q.card : ℝ) * (2 * (d : ℝ)) ^ 2 *
      Real.exp (-m * (⌊(L : ℝ) ^ (13 / 20 : ℝ)⌋₊ : ℝ)) ≤ Real.exp (-Real.sqrt L) / 2) :
    let B := starIncidence Q b
    let U := commonSpace (gram B) O A
    let T := (oddSquare B a).toEuclideanLin.restrict
      (oddSquare_preserves_orthogonal_commonSpace B haO haA)
    let hSym := (oddSquare_isSymmetric B sample).restrict_invariant
      (oddSquare_preserves_orthogonal_commonSpace B hSO hSA)
    (∀ i, Real.exp (-Real.sqrt L) ≤
      |hSym.eigenvalues (rfl : Module.finrank ℝ Uᗮ = Module.finrank ℝ Uᗮ) i - z|) →
    (∀ t (v : Uᗮ), |t - z| < Real.exp (-Real.sqrt L) / 2 →
      v ∈ eigenspace T t → ‖v‖ = 1 →
      ∀ j : Q, |(v : EuclideanSpace ℝ Q) j| ≤
        Real.exp (-m * (oddDistanceTo G hG j.val : ℝ))) →
    ∃ M : Matrix Q Q ℝ, IsProjectedInverse U (z • (1 : Matrix Q Q ℝ) - oddSquare B a) M ∧
      ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 * Real.exp (Real.sqrt L) ∧
      ∀ i j, |M i j| ≤ 2 * Real.exp (Real.sqrt L) := by
  dsimp only
  intro hgap hdecay
  let r := ⌊(L : ℝ) ^ (13 / 20 : ℝ)⌋₊
  let δ := Real.exp (-m * (r : ℝ))
  let g := Real.exp (-Real.sqrt L)
  have hnear (i : Q) (hi : oddDistanceTo G hG i.val < r + 1) : sample i = a i := by
    apply hagree i
    exact (show (oddDistanceTo G hG i.val : ℝ) ≤ (r : ℝ) by exact_mod_cast (Nat.lt_succ_iff.mp hi)).trans
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  obtain ⟨M, hM, hn, he⟩ := exists_star_projectedInverseMatrix_of_remote_completion
    Q b G hG (r + 1) hS ha hSO haO hSA haA hnear (z := z)
    (g := g) (δ := δ) (Real.exp_pos _) (Real.exp_pos _).le hsmall hgap
    (fun t v ht hv hu j hj => by
      apply (hdecay t v ht hv hu j).trans
      rw [Real.exp_le_exp]
      have hrj : (r : ℝ) ≤ oddDistanceTo G hG j.val := by
        exact_mod_cast (show r ≤ oddDistanceTo G hG j.val by omega)
      linarith [mul_le_mul_of_nonneg_left hrj hm])
  have hnorm : (g / 2)⁻¹ = 2 * Real.exp (Real.sqrt L) := by
    rw [inv_div, div_eq_mul_inv, show g = Real.exp (-Real.sqrt L) from rfl,
      ← Real.exp_neg, neg_neg]
  exact ⟨M, hM, hnorm ▸ hn, fun i j => hnorm ▸ he i j⟩

end QuantumPercolation.Finite
