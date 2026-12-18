import QuantumPercolation.Finite.Counts
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.Topology

/-! Constancy of the background index along an invertible symmetric
affine path. -/

namespace QuantumPercolation.Finite

open Matrix Filter
open scoped Matrix Topology

variable {e : Type*} [Fintype e] [DecidableEq e]

private theorem abs_quadratic_le_entry_sum (A : Matrix e e ℝ) (x : e → ℝ) :
    |A.toQuadraticForm' x| ≤ (∑ i, ∑ j, |A i j|) * ∑ i, (x i) ^ 2 := by
  have hprod (i j : e) : |x i * x j| ≤ ∑ k, (x k) ^ 2 := by
    have hi := Finset.single_le_sum (f := fun k => (x k)^2)
      (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
    have hj := Finset.single_le_sum (f := fun k => (x k)^2)
      (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
    rw [abs_mul]
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
  have hform : A.toQuadraticForm' x = ∑ i, ∑ j, x i * (A i j * x j) := by
    simp [matrixQuadratic_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hform]
  calc
    _ ≤ ∑ i, |∑ j, x i * (A i j * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |x i * (A i j * x j)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j| * ∑ k, (x k) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [show x i * (A i j * x j) = A i j * (x i * x j) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (hprod i j) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

private theorem quadratic_sub_smul (A V : Matrix e e ℝ) (s : ℝ) (x : e → ℝ) :
    (A - s • V).toQuadraticForm' x = A.toQuadraticForm' x - s * V.toQuadraticForm' x := by
  simp only [matrixQuadratic_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_sub, smul_eq_mul]

private theorem quadratic_smul_one (s : ℝ) (x : e → ℝ) :
    (s • (1 : Matrix e e ℝ)).toQuadraticForm' x = s * ∑ i, (x i) ^ 2 := by
  rw [matrixQuadratic_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  simp [dotProduct, pow_two]

/-- Perturbations of quadratic form size less than the gap at zero
preserve the strict negative index. -/
theorem negativeIndex_eq_of_quadratic_closeness (A B : Matrix e e ℝ)
    (hA : (-A).IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ i, δ < |hA.eigenvalues i|)
    (hclose : ∀ x, |A.toQuadraticForm' x - B.toQuadraticForm' x| ≤ δ * ∑ i, (x i)^2) :
    negativeIndex B = negativeIndex A := by
  have hzero : strictCountAbove (-A) 0 = negativeIndex A := by
    simp [strictCountAbove]
  have hplus : strictCountAbove (-A) δ = strictCountAbove (-A) 0 := by
    rw [strictCountAbove_eq _ hA, strictCountAbove_eq _ hA]
    congr 1
    ext i
    change δ < hA.eigenvalues i ↔ 0 < hA.eigenvalues i
    constructor
    · exact hδ.trans_lt
    · intro hi
      simpa [abs_of_pos hi] using hgap i
  have hminus : strictCountAbove (-A) (-δ) = strictCountAbove (-A) 0 := by
    rw [strictCountAbove_eq _ hA, strictCountAbove_eq _ hA]
    congr 1
    ext i
    change -δ < hA.eigenvalues i ↔ 0 < hA.eigenvalues i
    constructor
    · intro hi
      by_contra! hn
      have hg := hgap i
      rw [abs_of_nonpos hn] at hg
      linarith
    · intro hi
      linarith
  have hupper : negativeIndex B ≤ strictCountAbove (-A) (-δ) := by
    apply negativeIndex_anti_of_quadratic_le
    intro x
    have h := (abs_le.mp (hclose x)).2
    have he : (-δ • (1 : Matrix e e ℝ) - -A) = A - δ • 1 := by
      rw [neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
    have hone : (1 : Matrix e e ℝ).toQuadraticForm' x = ∑ i, (x i) ^ 2 := by
      simpa using quadratic_smul_one 1 x
    rw [he, quadratic_sub_smul, hone]
    linarith
  have hlower : strictCountAbove (-A) δ ≤ negativeIndex B := by
    apply negativeIndex_anti_of_quadratic_le
    intro x
    have h := (abs_le.mp (hclose x)).1
    have hf : (δ • (1 : Matrix e e ℝ) - -A).toQuadraticForm' x =
        A.toQuadraticForm' x + δ * ∑ i, (x i) ^ 2 := by
      calc
        _ = (δ • (1 : Matrix e e ℝ)).toQuadraticForm' x + A.toQuadraticForm' x := by
          simp only [matrixQuadratic_apply, sub_neg_eq_add, Matrix.add_mulVec, dotProduct_add]
        _ = _ := by rw [quadratic_smul_one, add_comm]
    rw [hf]
    linarith
  rw [hplus, hzero] at hlower
  rw [hminus, hzero] at hupper
  exact le_antisymm hupper hlower

/-- The strict negative count stays constant over an interval on which
the symmetric background matrix remains invertible. -/
theorem negativeIndex_affine_eq_endpoints (A V : Matrix e e ℝ)
    (hunit : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsUnit (A - s • V))
    (hherm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (A - s • V).IsHermitian) :
    negativeIndex A = negativeIndex (A - V) := by
  let I := Set.Icc (0 : ℝ) 1
  let H (s : I) := A - (s : ℝ) • V
  let C := ∑ i, ∑ j, |V i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlocal : IsLocallyConstant (fun s : I => negativeIndex (H s)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    have hA := (hherm s s.property).neg
    have heigen (i : e) : 0 < |hA.eigenvalues i| := by
      apply abs_pos.mpr
      intro hz
      have hs := hA.eigenvalues_mem_spectrum_real i
      rw [hz] at hs
      exact spectrum.not_isUnit_of_zero_mem ℝ hs ((hunit s s.property).neg)
    have hδ : Continuous (fun r : I => |(r : ℝ) - (s : ℝ)| * C) :=
      (continuous_subtype_val.sub continuous_const).abs.mul continuous_const
    have hgap : ∀ᶠ r : I in 𝓝 s, ∀ i : e, |(r : ℝ) - (s : ℝ)| * C < |hA.eigenvalues i| := by
      rw [eventually_all]
      exact fun i => hδ.continuousAt.eventually_lt continuousAt_const (by simpa using heigen i)
    filter_upwards [hgap] with r hr
    apply negativeIndex_eq_of_quadratic_closeness (H s) (H r) hA (mul_nonneg (abs_nonneg _) hC) hr
    intro x
    have hdiff : (H s).toQuadraticForm' x - (H r).toQuadraticForm' x =
        ((r : ℝ) - (s : ℝ)) * V.toQuadraticForm' x := by
      simp only [H, quadratic_sub_smul]
      ring
    rw [hdiff, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_quadratic_le_entry_sum V x) (abs_nonneg _)
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (convex_Icc _ _).isPreconnected
  have hzero : (0 : ℝ) ∈ I := by norm_num [I]
  have hone : (1 : ℝ) ∈ I := by norm_num [I]
  simpa [H] using hlocal.apply_eq_of_preconnectedSpace ⟨0, hzero⟩ ⟨1, hone⟩

end QuantumPercolation.Finite
