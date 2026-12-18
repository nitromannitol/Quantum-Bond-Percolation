import QuantumPercolation.Finite.InitialPowers
import QuantumPercolation.Finite.CompletionComparison
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Ring.Units

/-! Pointwise Neumann domination of the initial-scale resolvent by the
unactivated Gram walk series. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {o : Type*} [Fintype o] [DecidableEq o]

/-- The entries of powers preserve nonnegative entrywise domination. -/
theorem pow_nonneg_le_pow_of_entrywise (D K : Matrix o o ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hDK : ∀ i j, D i j ≤ K i j) :
    ∀ n : ℕ, ∀ i j, 0 ≤ (D ^ n) i j ∧ (D ^ n) i j ≤ (K ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, pow_zero]
    constructor
    · simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    · rfl
  | succ n ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    exact ⟨Finset.sum_nonneg fun k _ => mul_nonneg (ih i k).1 (hD k j),
      Finset.sum_le_sum fun k _ =>
        mul_le_mul (ih i k).2 (hDK k j) (hD k j) ((ih i k).1.trans (ih i k).2)⟩

/-- The entry of the matrix inverse above its operator norm is the
convergent Neumann series with the paper's normalization. -/
theorem hasSum_inv_shift_entry (A : Matrix o o ℝ) {t : ℝ} (ht : ‖A‖ < t) (i j : o) :
    HasSum (fun n : ℕ => (A ^ n) i j / t ^ (n + 1)) ((t • (1 : Matrix o o ℝ) - A)⁻¹ i j) := by
  have hp : 0 < t := (norm_nonneg _).trans_lt ht
  let U := t⁻¹ • A
  have hU : ‖U‖ < 1 := by
    calc
      _ ≤ ‖t⁻¹‖ * ‖A‖ := norm_smul_le _ _
      _ = ‖A‖ / t := by rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), div_eq_inv_mul]
      _ < _ := (div_lt_one hp).mpr ht
  have hunit : IsUnit (1 - U) := (Units.oneSub U hU).isUnit
  have hfactor : t • (1 : Matrix o o ℝ) - A = t • (1 - U) := by
    rw [smul_sub, show U = t⁻¹ • A from rfl, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hinv : (t • (1 : Matrix o o ℝ) - A)⁻¹ = t⁻¹ • (1 - U)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hfactor, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hseries : Ring.inverse (1 - U) = ∑' n : ℕ, U ^ n :=
    NormedRing.inverse_one_sub U hU
  rw [hinv, Matrix.nonsing_inv_eq_ringInverse, hseries]
  have hsum := (summable_geometric_of_norm_lt_one hU).hasSum.const_smul t⁻¹
  let eval : Matrix o o ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hentry : HasSum (fun n : ℕ => (t⁻¹ • U ^ n) i j) ((t⁻¹ • ∑' n : ℕ, U ^ n) i j) :=
    hsum.map eval.toContinuousLinearMap eval.toContinuousLinearMap.continuous
  convert hentry using 1
  funext n
  rw [show U = t⁻¹ • A from rfl, smul_pow, smul_smul, ← pow_succ', inv_pow, Matrix.smul_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- If a completion matrix is dominated entrywise by the unactivated Gram
matrix, the latter's Neumann series at the bottom of the window
dominates the inverse entry throughout the window. -/
theorem inv_shift_entry_le_neumann_of_entrywise (D K : Matrix o o ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hDK : ∀ i j, D i j ≤ K i j)
    {t t₀ : ℝ} (hDnorm : ‖D‖ < t₀) (hKnorm : ‖K‖ < t₀) (ht : t₀ ≤ t) (i j : o) :
    |((t • (1 : Matrix o o ℝ) - D)⁻¹) i j| ≤ ∑' n : ℕ, (K ^ n) i j / t₀ ^ (n + 1) := by
  have ht₀ := (norm_nonneg K).trans_lt hKnorm
  have ht' := ht₀.trans_le ht
  have hsumD := hasSum_inv_shift_entry D (hDnorm.trans_le ht) i j
  have hsumK := hasSum_inv_shift_entry K hKnorm i j
  have hnonneg n : 0 ≤ (D ^ n) i j / t ^ (n + 1) :=
    div_nonneg (pow_nonneg_le_pow_of_entrywise D K hD hDK n i j).1 (pow_nonneg ht'.le _)
  have hcompare n : (D ^ n) i j / t ^ (n + 1) ≤ (K ^ n) i j / t₀ ^ (n + 1) := by
    have hpow := pow_nonneg_le_pow_of_entrywise D K hD hDK n i j
    exact (div_le_div_of_nonneg_left hpow.1 (pow_pos ht₀ _) (pow_le_pow_left₀ ht₀.le ht _)).trans
      (div_le_div_of_nonneg_right hpow.2 (pow_nonneg ht₀.le _))
  rw [← hsumD.tsum_eq, abs_of_nonneg (tsum_nonneg hnonneg)]
  exact hsumD.summable.tsum_le_tsum hcompare hsumK.summable

/-- A spectral parameter above the Euclidean operator norm is in the
matrix resolvent set. -/
theorem isUnit_shift_of_norm_lt (D : Matrix o o ℝ) {t : ℝ} (ht : ‖D‖ < t) :
    IsUnit (t • (1 : Matrix o o ℝ) - D) := by
  have hp : 0 < t := (norm_nonneg _).trans_lt ht
  let U := t⁻¹ • D
  have hu : ‖U‖ < 1 := by
    calc
      _ ≤ ‖t⁻¹‖ * ‖D‖ := norm_smul_le _ _
      _ = ‖D‖ / t := by rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), div_eq_inv_mul]
      _ < _ := (div_lt_one hp).mpr ht
  have hfactor : t • (1 : Matrix o o ℝ) - D = (t • 1) * (1 - U) := by
    rw [smul_mul_assoc, one_mul, smul_sub, show U = t⁻¹ • D from rfl,
      smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [hfactor]
  exact (show IsUnit (t • (1 : Matrix o o ℝ)) from by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr hp.ne').map (algebraMap ℝ (Matrix o o ℝ))).mul
      (Units.oneSub U hu).isUnit

/-- On the actual initial box, the unactivated Gram series at the lower
endpoint dominates every continuous completion throughout the window. -/
theorem initial_cellBox_inv_entry_le {d : ℕ} (base : LatticeProb.Site (d + 1)) {s : ℕ} (hs : 0 < s)
    (b : StarPatterns (d + 1)) (a : oddCellSet (cellBox base s) → ℝ)
    (ha : ∀ i, a i ≤ 1) {t₀ t : ℝ}
    (h₀ : (2 * (d + 1 : ℕ) : ℝ)^2 - ((s : ℝ)^2)⁻¹ < t₀) (ht : t₀ ≤ t) :
    let B := starIncidence (oddCellSet (cellBox base s)) b
    let D := oddSquare B a
    let K := gram B
    IsUnit (t • (1 : Matrix (oddCellSet (cellBox base s)) (oddCellSet (cellBox base s)) ℝ) - D) ∧
      ∀ i j, |((t • (1 : Matrix (oddCellSet (cellBox base s)) (oddCellSet (cellBox base s)) ℝ) -
          D)⁻¹) i j| ≤ ∑' n : ℕ, (K ^ n) i j / t₀ ^ (n + 1) := by
  let Q := oddCellSet (cellBox base s)
  let B := starIncidence Q b
  let D := oddSquare B a
  let K := gram B
  have hK : ‖K‖ < t₀ := by
    rw [Matrix.l2_opNorm_def]
    have h := norm_oddSquare_cellBox_le base hs b (fun _ => 1) (fun _ => le_rfl)
    exact (show ‖K.toEuclideanLin.toContinuousLinearMap‖ ≤ _ from
      by simpa [K, B, Q, oddSquare, Function.comp_def, Matrix.diagonal_one] using h).trans_lt h₀
  have hD : ‖D‖ < t₀ := by
    rw [Matrix.l2_opNorm_def]
    exact (norm_oddSquare_cellBox_le base hs b a ha).trans_lt h₀
  refine ⟨isUnit_shift_of_norm_lt D (hD.trans_le ht), ?_⟩
  intro i j
  exact inv_shift_entry_le_neumann_of_entrywise D K
    (fun i j => (oddSquare_entry_bounds B (starIncidence_nonneg Q b) ha i j).1)
    (fun i j => (oddSquare_entry_bounds B (starIncidence_nonneg Q b) ha i j).2) hD hK ht i j

end QuantumPercolation.Finite
