import QuantumPercolation.Finite.BackgroundCube

/-! Restore the exceptional occupied columns and bound the count range. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix Classical

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

omit [Fintype e] [DecidableEq e] in
/-- The restored even matrix is the outer product of the restriction to
the occupied exceptional columns. -/
theorem evenSquare_binary_eq_restricted_mul_transpose (B : Matrix e o ℝ) (G : Finset o) :
    evenSquare B (binaryActivation (G : Set o)) =
      (B.submatrix id (fun i : G => i.val)) *
        (B.submatrix id (fun i : G => i.val)).transpose := by
  ext x y
  rw [evenSquare_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
  calc
    _ = ∑ i ∈ G, B x i * B y i := by
      calc
        _ = ∑ i, if i ∈ G then B x i * B y i else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ G <;> simp [binaryActivation, hi]
        _ = _ := by
          rw [← Finset.sum_filter]
          simp
    _ = _ := by rw [← Finset.sum_attach G]; rfl

/-- Exact strict-count equation of Section 5.1 with the occupied exceptional
columns restored and the background count fixed at its reference. -/
theorem strictCountAbove_restore_binary_eq
    (B : Matrix e o ℝ) (G : Finset o) (t : ℝ) (a a₀ : o → ℝ)
    (hu : IsUnit (background B t a))
    (hn : negativeIndex (background B t a) = negativeIndex (background B t a₀)) :
    let R := B.submatrix id (fun i : G => i.val)
    strictCountAbove (evenSquare B (a + binaryActivation (G : Set o))) t =
      negativeIndex (background B t a₀) +
      strictCountAbove (R.transpose * (background B t a)⁻¹ * R) 1 := by
  dsimp only
  rw [evenSquare_add, evenSquare_binary_eq_restricted_mul_transpose]
  letI : Invertible (t • (1 : Matrix e e ℝ) - evenSquare B a) :=
    Classical.choice hu.nonempty_invertible
  rw [strictCountAbove_add_mul_transpose _ _ _ (background_isHermitian B t a)]
  exact congrArg (fun n => n + strictCountAbove
    ((B.submatrix id (fun i : G => i.val)).transpose * (background B t a)⁻¹ *
      B.submatrix id (fun i : G => i.val)) 1) hn

/-- The restored count width between any two backgrounds of the same
strict inertia is at most the number of restored occupied columns. -/
theorem strictCountAbove_restore_binary_sub_le
    (B : Matrix e o ℝ) (G : Finset o) (t : ℝ) (a a' : o → ℝ)
    (hu : IsUnit (background B t a)) (hu' : IsUnit (background B t a'))
    (hn : negativeIndex (background B t a') = negativeIndex (background B t a)) :
    strictCountAbove (evenSquare B (a' + binaryActivation (G : Set o))) t -
      strictCountAbove (evenSquare B (a + binaryActivation (G : Set o))) t ≤ G.card := by
  rw [strictCountAbove_restore_binary_eq B G t a' a hu' hn,
    strictCountAbove_restore_binary_eq B G t a a hu rfl]
  let R := B.submatrix id (fun i : G => i.val)
  have h := strictCountAbove_le_card (R.transpose * (background B t a')⁻¹ * R) 1
  rw [Fintype.card_coe] at h
  change _ + strictCountAbove (R.transpose * (background B t a')⁻¹ * R) 1 -
    (_ + strictCountAbove (R.transpose * (background B t a)⁻¹ * R) 1) ≤ _
  omega

end QuantumPercolation.Finite
