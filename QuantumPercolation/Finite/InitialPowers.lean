import QuantumPercolation.Finite.InitialLattice

/-! The deterministic power bound paired with the annealed walk estimate. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

variable {o : Type*} [Fintype o] [DecidableEq o]

omit [DecidableEq o] in
theorem abs_euclidean_coordinate_le_norm (v : EuclideanSpace ℝ o) (i : o) : |v i| ≤ ‖v‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

theorem toEuclideanContinuous_pow (K : Matrix o o ℝ) (n : ℕ) :
    (K ^ n).toEuclideanLin.toContinuousLinearMap =
      K.toEuclideanLin.toContinuousLinearMap ^ n := by
  change (Matrix.toLpLin 2 2 (K ^ n)).toContinuousLinearMap =
    (Matrix.toLpLin 2 2 K).toContinuousLinearMap ^ n
  rw [Matrix.toLpLin_pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    rfl

/-- At positive powers every entry is bounded by the corresponding
power of the Euclidean operator norm bound. -/
theorem abs_pow_entry_le_of_norm (K : Matrix o o ℝ) {C : ℝ}
    (h : ‖K.toEuclideanLin.toContinuousLinearMap‖ ≤ C) {n : ℕ} (hn : 0 < n) (i j : o) :
    |(K ^ n) i j| ≤ C ^ n := by
  let T := K.toEuclideanLin.toContinuousLinearMap
  let u := EuclideanSpace.single j (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.single, PiLp.norm_single]
  have he : (T ^ n) u i = (K ^ n) i j := by
    rw [← toEuclideanContinuous_pow]
    change ((K ^ n) *ᵥ (⇑u)) i = (K ^ n) i j
    have hu' : (⇑u : o → ℝ) = Pi.single j 1 := by
      simp [u, EuclideanSpace.single]
    rw [hu', Matrix.mulVec_single_one]
    rfl
  rw [← he]
  calc
    _ ≤ ‖(T ^ n) u‖ := abs_euclidean_coordinate_le_norm _ _
    _ ≤ ‖T ^ n‖ := by
      rw [← mul_one ‖T ^ n‖, ← hu]
      exact (T ^ n).le_opNorm u
    _ ≤ C ^ n := (norm_pow_le' T hn).trans (pow_le_pow_left₀ (norm_nonneg _) h n)

/-- The power bound for the matrix K to which the alternating walks
apply. It holds for every pattern on a side-s box. -/
theorem starGram_pow_entry_le_cellBox {d : ℕ} (base : LatticeProb.Site (d + 1))
    {s : ℕ} (hs : 0 < s) (b : StarPatterns (d + 1)) {n : ℕ} (hn : 0 < n)
    (i j : oddCellSet (cellBox base s)) :
    (gram (starIncidence (oddCellSet (cellBox base s)) b) ^ n) i j ≤
      ((2 * (d + 1 : ℕ) : ℝ)^2 - ((s : ℝ)^2)⁻¹) ^ n := by
  apply (le_abs_self _).trans
  apply abs_pow_entry_le_of_norm _ _ hn
  have h := norm_oddSquare_cellBox_le base hs b (fun _ => 1) (fun _ => le_rfl)
  simpa [oddSquare, Function.comp_def, Matrix.diagonal_one] using h

end QuantumPercolation.Finite
