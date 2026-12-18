import QuantumPercolation.Finite.Bounds
import QuantumPercolation.Finite.Residual

/-! Quantitative perturbation estimates for sample versus completion in
the deterministic comparison after Lemma 6.1. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq o]

theorem oddSquare_entry_bounds (B : Matrix e o ℝ) (hB : ∀ y i, 0 ≤ B y i)
    {a : o → ℝ} (ha : ∀ i, a i ≤ 1) (i j : o) :
    0 ≤ oddSquare B a i j ∧ oddSquare B a i j ≤ gram B i j := by
  have hs (i : o) : Real.sqrt (a i) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using ha i⟩
  have hg := gram_nonneg B hB i j
  simp only [oddSquare, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]
  exact ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hg) (Real.sqrt_nonneg _),
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hg (hs i)) (Real.sqrt_nonneg _)).trans
      (mul_le_of_le_one_right hg (hs j))⟩

/-- Changed matrix entries only couple a remote column to another site.
A uniform coordinate bound on this remote set controls the perturbation
in Euclidean norm by Γ times box cardinality. -/
theorem norm_oddSquare_sub_apply_le_of_remote (B : Matrix e o ℝ)
    (hB : ∀ y i, 0 ≤ B y i) {Γ : ℝ}
    (hrow : ∀ i, ∑ j, gram B i j ≤ Γ) {a a' : o → ℝ}
    (ha : ∀ i, a i ≤ 1) (ha' : ∀ i, a' i ≤ 1)
    (r : o → ℕ) (R : ℕ) (hchange : ∀ i, a i ≠ a' i → R ≤ r i)
    (hrange : ∀ i j, gram B i j ≠ 0 → r i ≤ r j + 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {v : EuclideanSpace ℝ o} (hv : ∀ j, R - 1 ≤ r j → |v j| ≤ δ) :
    ‖(oddSquare B a).toEuclideanLin v - (oddSquare B a').toEuclideanLin v‖ ≤
      (Fintype.card o : ℝ) * Γ * δ := by
  let D := oddSquare B a - oddSquare B a'
  have hD (i j : o) : |D i j| ≤ gram B i j := by
    have hi := oddSquare_entry_bounds B hB ha i j
    have hj := oddSquare_entry_bounds B hB ha' i j
    change |oddSquare B a i j - oddSquare B a' i j| ≤ gram B i j
    exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hj.1, hi.2]⟩
  have hj (i j : o) (hd : D i j ≠ 0) : R - 1 ≤ r j := by
    have hk : gram B i j ≠ 0 := by
      intro he
      exact hd (abs_eq_zero.mp (le_antisymm ((hD i j).trans_eq he) (abs_nonneg _)))
    by_cases hi : a i = a' i
    · have hne : a j ≠ a' j := by
        intro hj'
        apply hd
        simp [D, oddSquare, hi, hj']
      exact (Nat.sub_le _ _).trans (hchange j hne)
    · have h₁ := hchange i hi
      have h₂ := hrange i j hk
      omega
  have hcoord (i : o) : |(D.toEuclideanLin v) i| ≤ Γ * δ := by
    change |∑ j, D i j * v j| ≤ _
    calc
      _ ≤ ∑ j, |D i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, gram B i j * δ := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hne : D i j = 0
        · simp [hne, mul_nonneg (gram_nonneg B hB i j) hδ]
        · rw [abs_mul]
          exact mul_le_mul (hD i j) (hv j (hj i j hne)) (abs_nonneg _) (gram_nonneg B hB i j)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow i) hδ
  have hform : ‖D.toEuclideanLin v‖ ≤ ∑ i, |(D.toEuclideanLin v) i| := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i => |(D.toEuclideanLin v) i|) (fun i _ => abs_nonneg _)
  have hnorm : ‖D.toEuclideanLin v‖ ≤ (Fintype.card o : ℝ) * Γ * δ := by
    exact hform.trans ((Finset.sum_le_sum fun i _ => hcoord i).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
  simpa only [D, map_sub, LinearMap.sub_apply] using hnorm

end QuantumPercolation.Finite
