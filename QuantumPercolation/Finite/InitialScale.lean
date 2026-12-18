import QuantumPercolation.Finite.Counts

/-! Deterministic difference-form and path Poincaré inequalities used
for the initial scale. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

private theorem sum_range_difference (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The one-dimensional Dirichlet Poincaré inequality with the side
length squared as constant. The value at the exterior endpoint is zero. -/
theorem path_poincare (f : ℕ → ℝ) (n : ℕ) (hzero : f 0 = 0) :
    ∑ i ∈ Finset.range n, f (i + 1) ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ i ∈ Finset.range n, (f (i + 1) - f i) ^ 2 := by
  let d := fun i : ℕ => f (i + 1) - f i
  let S := ∑ i ∈ Finset.range n, d i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpoint (i : ℕ) (hi : i ∈ Finset.range n) : f (i + 1) ^ 2 ≤ (n : ℝ) * S := by
    have hin : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hs : ∑ j ∈ Finset.range (i + 1), d j ^ 2 ≤ S := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hin)
        (fun j _ _ => sq_nonneg _)
    have hx := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (i + 1)) (fun _ => (1 : ℝ)) d
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hx
    have hf : ∑ j ∈ Finset.range (i + 1), d j = f (i + 1) := by
      change (∑ j ∈ Finset.range (i + 1), (f (j + 1) - f j)) = f (i + 1)
      rw [sum_range_difference, hzero, sub_zero]
    rw [hf] at hx
    have hn : (↑(i + 1) : ℝ) ≤ n := by exact_mod_cast hin
    exact hx.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hn hS))
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (n : ℝ) * S := Finset.sum_le_sum hpoint
    _ = _ := by simp [S, d, Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]

variable {o : Type*} [Fintype o] [DecidableEq o]

/-- For a symmetric Gram-type matrix the difference form consists of the
edge square differences and the row-sum deficit potential. -/
theorem diagonal_deficit_form (K : Matrix o o ℝ) (hK : K.IsSymm) (Γ : ℝ) (x : o → ℝ) :
    (Γ • (1 : Matrix o o ℝ) - K).toQuadraticForm' x =
      ∑ i, (Γ - ∑ j, K i j) * (x i) ^ 2 +
        (∑ i, ∑ j, K i j * (x i - x j) ^ 2) / 2 := by
  let R := ∑ i, (∑ j, K i j) * (x i) ^ 2
  let Q := x ⬝ᵥ (K *ᵥ x)
  have hleft :
      (Γ • (1 : Matrix o o ℝ) - K).toQuadraticForm' x =
        Γ * (∑ i, (x i) ^ 2) - Q := by
    rw [matrixQuadratic_apply, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul]
    simp [Q, dotProduct, pow_two]
  have hR₁ : ∑ i, ∑ j, K i j * (x i) ^ 2 = R := by
    simp [R, Finset.sum_mul]
  have hR₂ : ∑ i, ∑ j, K i j * (x j) ^ 2 = R := by
    rw [Finset.sum_comm, ← hR₁]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show K j i = K i j from congrFun (congrFun hK i) j]
  have hQ : ∑ i, ∑ j, K i j * x i * x j = Q := by
    simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hright : (∑ i, ∑ j, K i j * (x i - x j) ^ 2) = R + R - 2 * Q := by
    simp_rw [show ∀ i j, K i j * (x i - x j) ^ 2 =
      K i j * (x i) ^ 2 + K i j * (x j) ^ 2 - 2 * (K i j * x i * x j) by
        intro i j
        ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hR₁, hR₂, hQ]
  rw [hleft, hright]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change Γ * (∑ i, (x i) ^ 2) - Q = Γ * (∑ i, (x i) ^ 2) - R + (R + R - 2 * Q) / 2
  ring

end QuantumPercolation.Finite
