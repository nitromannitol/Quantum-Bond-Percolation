import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The integer characteristic-polynomial estimate in Section 6. The
Kronecker difference handles comparisons between distinct blocks. -/

namespace QuantumPercolation.Finite

open Matrix Polynomial
open scoped Kronecker

private theorem trailingCoeff_X_sub_C_real (x : ℝ) :
    (X - C x).trailingCoeff = if x = 0 then 1 else -x := by
  split_ifs with hx
  · simp [hx, trailingCoeff, natTrailingDegree_X]
  · rw [trailingCoeff_eq_coeff_zero]
    · simp
    · simpa using hx

private theorem trailingCoeff_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    (∏ i ∈ s, f i).trailingCoeff = ∏ i ∈ s, (f i).trailingCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trailingCoeff]
  | insert i s hi ih => simp [hi, trailingCoeff_mul, ih]

/-- In an integer polynomial split over the reals, the product of the
absolute values of the nonzero roots is at least one. -/
theorem one_le_prod_abs_nonzero_roots {ι : Type*} [Fintype ι]
    (p : ℤ[X]) (f : ι → ℝ)
    (hp : p.map (Int.castRingHom ℝ) = ∏ i, (X - C (f i))) :
    1 ≤ ∏ i, (if f i = 0 then 1 else |f i|) := by
  classical
  let q := p.map (Int.castRingHom ℝ)
  have hq : q ≠ 0 := by
    rw [show q = ∏ i, (X - C (f i)) from hp]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (f i)
  have hc : q.trailingCoeff = (p.coeff q.natTrailingDegree : ℝ) :=
    coeff_map _ _
  have hn : p.coeff q.natTrailingDegree ≠ 0 := by
    intro h
    apply trailingCoeff_nonzero_iff_nonzero.mpr hq
    simp [hc, h]
  calc
    (1 : ℝ) ≤ |q.trailingCoeff| := by
      rw [hc, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
      exact Int.one_le_abs hn
    _ = ∏ i, (if f i = 0 then 1 else |f i|) := by
      rw [show q = ∏ i, (X - C (f i)) from hp, trailingCoeff_prod_real, Finset.abs_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [trailingCoeff_X_sub_C_real]
      split_ifs <;> simp

/-- A nonzero root of an integer polynomial with all roots bounded by R
is at distance at least R to the power minus its degree from zero. -/
theorem inv_pow_card_le_abs_root {ι : Type*} [Fintype ι] (p : ℤ[X]) (f : ι → ℝ)
    (hp : p.map (Int.castRingHom ℝ) = ∏ i, (X - C (f i)))
    {R : ℝ} (hR : 1 ≤ R) (hf : ∀ j, |f j| ≤ R) (i : ι) (hi : f i ≠ 0) :
    (R ^ Fintype.card ι)⁻¹ ≤ |f i| := by
  classical
  let g := fun j => if f j = 0 then (1 : ℝ) else |f j|
  have hg : ∀ j, g j ≤ R := fun j => by
    dsimp [g]
    split_ifs
    · exact hR
    · exact hf j
  have hnonneg : 0 ≤ |f i| := abs_nonneg _
  have hprod := one_le_prod_abs_nonzero_roots p f hp
  change 1 ≤ ∏ j, g j at hprod
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), show g i = |f i| by simp [g, hi]] at hprod
  have hupper : ∏ j ∈ Finset.univ.erase i, g j ≤ R ^ Fintype.card ι := by
    calc
      _ ≤ R ^ (Finset.univ.erase i).card := by
        rw [← Finset.prod_const]
        apply Finset.prod_le_prod
        · intro j _
          dsimp [g]
          split_ifs <;> positivity
        · intro j _
          exact hg j
      _ ≤ R ^ Fintype.card ι :=
        pow_le_pow_right₀ hR ((Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans_eq Finset.card_univ)
  rw [inv_eq_one_div, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hR) _)]
  exact hprod.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hupper hnonneg)

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem charpoly_kronecker_difference {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ (1 : Matrix n n ℝ) - (1 : Matrix m m ℝ) ⊗ₖ B).charpoly =
      ∏ ij : m × n, (X - C (hA.eigenvalues ij.1 - hB.eigenvalues ij.2)) := by
  let U : Matrix m m ℝ := hA.eigenvectorUnitary
  let V : Matrix n n ℝ := hB.eigenvectorUnitary
  let U' : Matrix m m ℝ := ↑(star hA.eigenvectorUnitary)
  let V' : Matrix n n ℝ := ↑(star hB.eigenvectorUnitary)
  have hU : U' * U = 1 := Unitary.coe_star_mul_self _
  have hV : V' * V = 1 := Unitary.coe_star_mul_self _
  have hU' : U * U' = 1 := Unitary.coe_mul_star_self _
  have hV' : V * V' = 1 := Unitary.coe_mul_star_self _
  have hAd : U * diagonal hA.eigenvalues * U' = A := hA.spectral_theorem.symm
  have hBd : V * diagonal hB.eigenvalues * V' = B := hB.spectral_theorem.symm
  let d : m × n → ℝ := fun ij => hA.eigenvalues ij.1 - hB.eigenvalues ij.2
  have hd : diagonal d = diagonal hA.eigenvalues ⊗ₖ (1 : Matrix n n ℝ) -
      (1 : Matrix m m ℝ) ⊗ₖ diagonal hB.eigenvalues := by
    rw [← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal,
      diagonal_kronecker_diagonal, ← diagonal_sub]
    simp
  have hconj : (U ⊗ₖ V) * diagonal d * (U' ⊗ₖ V') =
      A ⊗ₖ (1 : Matrix n n ℝ) - (1 : Matrix m m ℝ) ⊗ₖ B := by
    rw [hd, Matrix.mul_sub, Matrix.sub_mul]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hAd, hBd, hU', hV']
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one, Matrix.one_mul, Matrix.charpoly_diagonal]

/-- Distinct eigenvalues of integer Hermitian blocks are separated by the
inverse power of the pairwise difference bound, with exponent the product
of their dimensions. -/
theorem inv_pow_card_mul_le_abs_eigenvalue_sub (A : Matrix m m ℤ) (B : Matrix n n ℤ)
    (hA : (A.map (Int.castRingHom ℝ)).IsHermitian) (hB : (B.map (Int.castRingHom ℝ)).IsHermitian)
    {R : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ i j, |hA.eigenvalues i - hB.eigenvalues j| ≤ R) (i : m) (j : n)
    (hne : hA.eigenvalues i ≠ hB.eigenvalues j) :
    (R ^ (Fintype.card m * Fintype.card n))⁻¹ ≤ |hA.eigenvalues i - hB.eigenvalues j| := by
  let T := A ⊗ₖ (1 : Matrix n n ℤ) - (1 : Matrix m m ℤ) ⊗ₖ B
  have hmap : T.map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) ⊗ₖ (1 : Matrix n n ℝ) -
        (1 : Matrix m m ℝ) ⊗ₖ B.map (Int.castRingHom ℝ) := by
    ext ⟨x, y⟩ ⟨u, v⟩
    change (↑(A x u * (1 : Matrix n n ℤ) y v - (1 : Matrix m m ℤ) x u * B y v) : ℝ) =
      (A x u : ℝ) * (1 : Matrix n n ℝ) y v - (1 : Matrix m m ℝ) x u * (B y v : ℝ)
    by_cases hx : x = u <;> by_cases hy : y = v <;> simp [Matrix.one_apply, hx, hy]
  have hpoly : T.charpoly.map (Int.castRingHom ℝ) =
      ∏ ij : m × n, (X - C (hA.eigenvalues ij.1 - hB.eigenvalues ij.2)) := by
    rw [← Matrix.charpoly_map, hmap]
    exact charpoly_kronecker_difference hA hB
  rw [← Fintype.card_prod]
  exact inv_pow_card_le_abs_root T.charpoly _ hpoly hR
    (fun ij => hbound ij.1 ij.2) (i, j) (sub_ne_zero.mpr hne)

end QuantumPercolation.Finite
