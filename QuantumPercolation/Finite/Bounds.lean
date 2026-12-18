import QuantumPercolation.Finite.Incidence
import QuantumPercolation.Finite.IntegerSpectrum

/-! Row-sum bounds for incidence Gram matrices and the integer blocks of
Section 6. -/

namespace QuantumPercolation.Finite

open Matrix

variable {e o : Type*} [Fintype e] [Fintype o]

omit [Fintype o] in
theorem gram_apply (B : Matrix e o ℝ) (i j : o) :
    gram B i j = ∑ x, B x i * B x j := by
  simp [gram, Matrix.mul_apply]

omit [Fintype o] in
theorem gram_nonneg (B : Matrix e o ℝ) (hB : ∀ x i, 0 ≤ B x i) (i j : o) :
    0 ≤ gram B i j := by
  rw [gram_apply]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hB x i) (hB x j)

omit [Fintype o] in
theorem gram_transpose (B : Matrix e o ℝ) : (gram B).transpose = gram B := by
  simp [gram]

theorem sum_gram_le (B : Matrix e o ℝ) (hB : ∀ x i, 0 ≤ B x i)
    {R C : ℝ} (hR : 0 ≤ R) (hrow : ∀ x, ∑ j, B x j ≤ R)
    (hcol : ∀ i, ∑ x, B x i ≤ C) (i : o) :
    ∑ j, gram B i j ≤ R * C := by
  simp only [gram_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    ∑ x, B x i * ∑ j, B x j ≤ ∑ x, B x i * R :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hB x i)
    _ = (∑ x, B x i) * R := by rw [Finset.sum_mul]
    _ ≤ R * C := by rw [mul_comm R C]; exact mul_le_mul_of_nonneg_right (hcol i) hR

/-- An absolute row-sum bound controls all eigenvalues of a real Hermitian matrix. -/
theorem abs_eigenvalue_le_of_row_sum [DecidableEq o] {K : Matrix o o ℝ}
    (hK : K.IsHermitian) {R : ℝ} (hrow : ∀ i, ∑ j, |K i j| ≤ R) (k : o) :
    |hK.eigenvalues k| ≤ R := by
  let v := hK.eigenvectorBasis k
  have hnorm : ‖v‖ = 1 := hK.eigenvectorBasis.orthonormal.1 k
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    ⟨k, Finset.mem_univ k⟩
  have hpos : 0 < |v i| := by
    by_contra! hn
    have hz : v = 0 := by
      apply PiLp.ext
      intro j
      have hj := (hi j (Finset.mem_univ j)).trans hn
      simpa using hj
    simp [hz] at hnorm
  have heigen : ∑ j, K i j * v j = hK.eigenvalues k * v i :=
    congrFun (hK.mulVec_eigenvectorBasis k) i
  apply le_of_mul_le_mul_right _ hpos
  calc
    |hK.eigenvalues k| * |v i| = |∑ j, K i j * v j| := by rw [heigen, abs_mul]
    _ ≤ ∑ j, |K i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |K i j| * |v i| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (abs_nonneg _)
    _ ≤ R * |v i| := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow i) hpos.le

/-- The separation bound for blocks of size at most N with absolute row
sums at most Γ. This gives the matrix inequality in the proof of Lemma 6.1. -/
theorem inv_two_mul_pow_sq_le_abs_eigenvalue_sub [DecidableEq e] [DecidableEq o]
    (A : Matrix e e ℤ) (B : Matrix o o ℤ)
    (hA : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (hB : (B.map (Int.castRingHom ℝ)).IsHermitian)
    {Γ : ℝ} (hΓ : 1 ≤ 2 * Γ) {N : ℕ} (hAe : Fintype.card e ≤ N) (hBo : Fintype.card o ≤ N)
    (hrowA : ∀ i, ∑ j, |(A i j : ℝ)| ≤ Γ)
    (hrowB : ∀ i, ∑ j, |(B i j : ℝ)| ≤ Γ)
    (i : e) (j : o) (hne : hA.eigenvalues i ≠ hB.eigenvalues j) :
    ((2 * Γ) ^ (N ^ 2))⁻¹ ≤ |hA.eigenvalues i - hB.eigenvalues j| := by
  have hbound (i' : e) (j' : o) : |hA.eigenvalues i' - hB.eigenvalues j'| ≤ 2 * Γ := by
    calc
      _ ≤ |hA.eigenvalues i'| + |hB.eigenvalues j'| := abs_sub _ _
      _ ≤ Γ + Γ := add_le_add (abs_eigenvalue_le_of_row_sum hA hrowA i')
        (abs_eigenvalue_le_of_row_sum hB hrowB j')
      _ = _ := (two_mul Γ).symm
  apply le_trans _ (inv_pow_card_mul_le_abs_eigenvalue_sub A B hA hB hΓ hbound i j hne)
  apply inv_anti₀ (pow_pos (zero_lt_one.trans_le hΓ) _)
  exact pow_le_pow_right₀ hΓ (by simpa [pow_two] using Nat.mul_le_mul hAe hBo)

end QuantumPercolation.Finite
