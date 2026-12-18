import QuantumPercolation.Finite.Common

/-! A single activation test with unchanged multiplicity forces the
corresponding free row to annihilate the base odd eigenspace. -/

namespace QuantumPercolation.Finite

open Matrix LinearMap Module.End InnerProductSpace
open scoped RealInnerProductSpace Matrix

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

/-- A binary activation with precisely the specified occupied sites. -/
noncomputable def binaryActivation (O : Set o) (i : o) : ℝ := by
  classical
  exact if i ∈ O then 1 else 0

/-- The even-side change from a zero activation to one as a linear map. -/
theorem evenSquare_update_one_toEuclideanLin (B : Matrix e o ℝ) {a : o → ℝ}
    {i : o} (hz : a i = 0) :
    (evenSquare B (Function.update a i 1)).toEuclideanLin =
      (evenSquare B a).toEuclideanLin +
        (rankOne ℝ (WithLp.toLp 2 fun x => B x i) (WithLp.toLp 2 fun x => B x i)).toLinearMap := by
  let b : EuclideanSpace ℝ e := WithLp.toLp 2 fun x => B x i
  have hu := evenSquare_update B a i 1
  rw [hz, zero_add, one_smul] at hu
  rw [hu, map_add]
  congr 1
  have h := symm_toEuclideanLin_rankOne b b
  rw [star_trivial] at h
  exact (Matrix.toEuclideanLin.eq_symm_apply.mp h.symm)

/-- If every single activation of a free site maintains the base
multiplicity at a nonzero energy, its whole base odd eigenspace is common. -/
theorem eigenspace_binary_oddSquare_le_commonSummand (B : Matrix e o ℝ) (O A : Set o) {t : ℝ}
    (ht : t ≠ 0) (hdisj : Disjoint O A)
    (hcount : ∀ i ∈ A,
      Module.finrank ℝ (eigenspace
        (evenSquare B (Function.update (binaryActivation O) i 1)).toEuclideanLin t) =
      Module.finrank ℝ (eigenspace (evenSquare B (binaryActivation O)).toEuclideanLin t)) :
    eigenspace (oddSquare B (binaryActivation O)).toEuclideanLin t ≤
      commonSummand (gram B) O A t := by
  classical
  intro v hv
  let a := binaryActivation O
  let W := diagonal (Real.sqrt ∘ a)
  let C := B * W
  have hO : ∀ i ∈ O, a i = 1 := fun i hi => by simp [a, binaryActivation, hi]
  have hzero : ∀ i ∉ O, a i = 0 := fun i hi => by simp [a, binaryActivation, hi]
  have hnonneg : ∀ i, 0 ≤ a i := by
    intro i
    by_cases hi : i ∈ O <;> simp [hO, hzero, hi]
  have hvEq : oddSquare B a *ᵥ (⇑v) = t • ⇑v := by
    exact congrArg WithLp.ofLp (mem_eigenspace_iff.mp hv)
  have hvCoord (i : o) : (W *ᵥ (gram B *ᵥ (W *ᵥ (⇑v)))) i = t * v i := by
    have h := congrFun hvEq i
    rw [show oddSquare B a = W * gram B * W from rfl, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at h
    exact h
  have hsupport (i : o) (hi : i ∉ O) : v i = 0 := by
    have h := hvCoord i
    rw [Matrix.mulVec_diagonal] at h
    have hz : t * v i = 0 := by simpa [hzero i hi] using h.symm
    exact (mul_eq_zero.mp hz).resolve_left ht
  have hdiag : W *ᵥ (⇑v) = ⇑v := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ O <;> simp [hO, hsupport, hi]
  have hCv : C *ᵥ (⇑v) = B *ᵥ (⇑v) := by
    rw [show C = B * W from rfl, ← Matrix.mulVec_mulVec, hdiag]
  let w : EuclideanSpace ℝ e := WithLp.toLp 2 (B *ᵥ (⇑v))
  have hw : w ∈ eigenspace (evenSquare B a).toEuclideanLin t := by
    apply mem_eigenspace_iff.mpr
    apply WithLp.ofLp_injective
    change evenSquare B a *ᵥ (B *ᵥ ⇑v) = t • (B *ᵥ ⇑v)
    rw [← hCv, evenSquare_eq_mul_transpose B hnonneg, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ C.transpose C, ← oddSquare_eq_transpose_mul, hvEq, Matrix.mulVec_smul]
  have hM : (evenSquare B a).toEuclideanLin.IsSymmetric := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    rw [evenSquare_eq_mul_transpose B hnonneg, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  refine ⟨hsupport, ?_, ?_⟩
  · intro i hi
    have h := hvCoord i
    rw [hdiag, show W = diagonal (Real.sqrt ∘ a) from rfl, Matrix.mulVec_diagonal] at h
    change (gram B *ᵥ ⇑v) i = t * v i
    simpa only [Function.comp_apply, hO i hi, Real.sqrt_one, one_mul] using h
  · intro i hi
    have hz := hzero i (fun h => Set.disjoint_left.mp hdisj h hi)
    have hdim := hcount i hi
    rw [evenSquare_update_one_toEuclideanLin B hz] at hdim
    have ho := inner_eq_zero_of_finrank_eigenspace_add_rankOne_eq hM hw hdim
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at ho
    change (gram B *ᵥ ⇑v) i = 0
    rw [gram, ← Matrix.mulVec_mulVec]
    exact ho

end QuantumPercolation.Finite
