import QuantumPercolation.Finite.ProjectedMatrix
import QuantumPercolation.Finite.UniformGap
import QuantumPercolation.Finite.CompletionGap

/-! Shifted matrix versions of the complementary spectral estimates. -/

namespace QuantumPercolation.Finite

open Matrix LinearMap Module.End
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Represent the shifted complementary inverse equivalence as an
ambient matrix without increasing its norm. -/
theorem exists_projectedInverseMatrix_of_shift_equiv (D : Matrix ι ι ℝ)
    (U : Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : ∀ v ∈ U, D.toEuclideanLin v ∈ U)
    (hperp : ∀ v ∈ Uᗮ, D.toEuclideanLin v ∈ Uᗮ)
    (t : ℝ) (e : Uᗮ ≃ₗ[ℝ] Uᗮ)
    (he : e.toLinearMap = t • LinearMap.id - D.toEuclideanLin.restrict hperp) :
    ∃ R : Matrix ι ι ℝ, IsProjectedInverse U (t • (1 : Matrix ι ι ℝ) - D) R ∧
      ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖e.symm.toLinearMap.toContinuousLinearMap‖ ∧
      ∀ i j, |R i j| ≤ ‖e.symm.toLinearMap.toContinuousLinearMap‖ := by
  let M := t • (1 : Matrix ι ι ℝ) - D
  have hM : M.toEuclideanLin = t • LinearMap.id - D.toEuclideanLin := by
    simp [M, Matrix.toLpLin_one]
  have hU' : ∀ v ∈ U, M.toEuclideanLin v ∈ U := by
    intro v hv
    rw [hM]
    exact U.sub_mem (U.smul_mem t hv) (hU v hv)
  have hperp' : ∀ v ∈ Uᗮ, M.toEuclideanLin v ∈ Uᗮ := by
    intro v hv
    rw [hM]
    exact Uᗮ.sub_mem (Uᗮ.smul_mem t hv) (hperp v hv)
  have he' : e.toLinearMap = M.toEuclideanLin.restrict hperp' := by
    rw [he]
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change t • (v : EuclideanSpace ℝ ι) - D.toEuclideanLin v = M.toEuclideanLin v
    rw [hM]
    rfl
  exact exists_projectedInverseMatrix_of_equiv U M hU' hperp' e he'

/-- A complementary spectral gap for a symmetric matrix gives the
projected resolvent matrix throughout the smaller energy window. -/
theorem exists_projectedInverseMatrix_of_window (D : Matrix ι ι ℝ)
    (hD : D.toEuclideanLin.IsSymmetric) (U : Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : ∀ v ∈ U, D.toEuclideanLin v ∈ U)
    (hperp : ∀ v ∈ Uᗮ, D.toEuclideanLin v ∈ Uᗮ)
    {s : Set ℝ} (hs : spectralSubspace D.toEuclideanLin s ≤ U)
    {z t r : ℝ} (hr : 0 < r) (ht : |t - z| ≤ r / 2)
    (hball : ∀ x, |x - z| < r → x ∈ s) :
    ∃ R : Matrix ι ι ℝ, IsProjectedInverse U (t • (1 : Matrix ι ι ℝ) - D) R ∧
      ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ (r / 2)⁻¹ ∧
      ∀ i j, |R i j| ≤ (r / 2)⁻¹ := by
  obtain ⟨e, he, hn⟩ := exists_inverse_norm_le_on_orthogonal_of_window hD hperp hs hr ht hball
  obtain ⟨R, hR, hRn, hRe⟩ := exists_projectedInverseMatrix_of_shift_equiv D U hU hperp t e he
  exact ⟨R, hR, hRn.trans hn, fun i j => (hRe i j).trans hn⟩

end QuantumPercolation.Finite
