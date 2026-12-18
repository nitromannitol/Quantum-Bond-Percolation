import QuantumPercolation.ScaleTest

/-! Matrix representation of the common complementary inverse. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each coordinate entry is bounded by the Euclidean operator norm. -/
theorem abs_entry_le_opNorm_toEuclideanLin (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  have hentry : (M.toEuclideanLin v) i = M i j := by
    simp [v, Matrix.toLpLin_apply, EuclideanSpace.single]
  rw [← hentry, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (M.toEuclideanLin v) i).trans
    (by simpa [hv] using M.toEuclideanLin.toContinuousLinearMap.le_opNorm v)

/-- The ambient inverse matrix satisfies all three projected-inverse
identities, including on the discarded subspace. -/
theorem isProjectedInverse_projectedInverse (U : Submodule ℝ (EuclideanSpace ℝ ι))
    (M : Matrix ι ι ℝ)
    (hU : ∀ x ∈ U, M.toEuclideanLin x ∈ U)
    (hperp : ∀ x ∈ Uᗮ, M.toEuclideanLin x ∈ Uᗮ)
    (hbij : Function.Bijective (M.toEuclideanLin.restrict hperp)) :
    IsProjectedInverse U M (Matrix.toEuclideanLin.symm
      (projectedInverse U M.toEuclideanLin hperp hbij)) := by
  let e := LinearEquiv.ofBijective (M.toEuclideanLin.restrict hperp) hbij
  unfold IsProjectedInverse
  simp only [LinearEquiv.apply_symm_apply]
  refine ⟨projectedInverse_apply U M.toEuclideanLin hU hperp hbij, ?_, ?_⟩
  · intro v
    exact congrArg Subtype.val (e.apply_symm_apply (Uᗮ.orthogonalProjectionOnto v))
  · intro v hv
    change (e.symm (Uᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℝ ι) = 0
    rw [U.orthogonalProjectionOnto_orthogonal_apply_eq_zero hv, map_zero]
    rfl

/-- An inverse bound on the complementary restriction gives the same
entry bound for the ambient projected inverse matrix. -/
theorem exists_projectedInverseMatrix_of_equiv (U : Submodule ℝ (EuclideanSpace ℝ ι))
    (M : Matrix ι ι ℝ)
    (hU : ∀ x ∈ U, M.toEuclideanLin x ∈ U)
    (hperp : ∀ x ∈ Uᗮ, M.toEuclideanLin x ∈ Uᗮ)
    (e : Uᗮ ≃ₗ[ℝ] Uᗮ) (he : e.toLinearMap = M.toEuclideanLin.restrict hperp) :
    ∃ R : Matrix ι ι ℝ, IsProjectedInverse U M R ∧
      ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖e.symm.toLinearMap.toContinuousLinearMap‖ ∧
      ∀ i j, |R i j| ≤ ‖e.symm.toLinearMap.toContinuousLinearMap‖ := by
  have hbij : Function.Bijective (M.toEuclideanLin.restrict hperp) := by
    rw [← he]
    exact e.bijective
  let T := projectedInverse U M.toEuclideanLin hperp hbij
  let R : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm T
  have hR : R.toEuclideanLin = T := LinearEquiv.apply_symm_apply _ _
  have he' : LinearEquiv.ofBijective (M.toEuclideanLin.restrict hperp) hbij = e := by
    apply LinearEquiv.ext
    intro x
    exact (LinearMap.congr_fun he x).symm
  have hop : ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖e.symm.toLinearMap.toContinuousLinearMap‖ := by
    rw [hR]
    apply ContinuousLinearMap.opNorm_le_bound T.toContinuousLinearMap
      (norm_nonneg e.symm.toLinearMap.toContinuousLinearMap)
    intro v
    change ‖((LinearEquiv.ofBijective (M.toEuclideanLin.restrict hperp) hbij).symm
      (Uᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℝ ι)‖ ≤ _
    rw [he']
    exact (e.symm.toLinearMap.toContinuousLinearMap.le_opNorm
      (Uᗮ.orthogonalProjectionOnto v)).trans
      (mul_le_mul_of_nonneg_left (Uᗮ.norm_orthogonalProjectionOnto_apply_le v) (norm_nonneg _))
  exact ⟨R, isProjectedInverse_projectedInverse U M hU hperp hbij, hop,
    fun i j => (abs_entry_le_opNorm_toEuclideanLin R i j).trans hop⟩

end QuantumPercolation.Finite
