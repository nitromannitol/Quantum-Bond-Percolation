import QuantumPercolation.Finite.Incidence

/-! Common odd eigenvectors for all completions of the free activations. -/

namespace QuantumPercolation.Finite

open Matrix LinearMap Module.End
open scoped Matrix

variable {o : Type*} [Fintype o] [DecidableEq o]

/-- The common eigenvectors at one energy, already extended by zero from the
occupied frozen set. The second set argument consists of the free sites. -/
def commonSummand (K : Matrix o o ℝ) (O A : Set o) (t : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ o) where
  carrier := {v |
    (∀ i ∉ O, v i = 0) ∧
    (∀ i ∈ O, (K.toEuclideanLin v) i = t * v i) ∧
    (∀ i ∈ A, (K.toEuclideanLin v) i = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu, huO, huA⟩ ⟨hv, hvO, hvA⟩
    refine ⟨fun i hi => by simp [hu i hi, hv i hi], ?_, ?_⟩
    · intro i hi
      simp [map_add, huO i hi, hvO i hi, mul_add]
    · intro i hi
      simp [map_add, huA i hi, hvA i hi]
  smul_mem' := by
    rintro s u ⟨hu, huO, huA⟩
    refine ⟨fun i hi => by simp [hu i hi], ?_, ?_⟩
    · intro i hi
      simp [map_smul, huO i hi, mul_left_comm s t]
    · intro i hi
      simp [map_smul, huA i hi]

/-- The span of all the common summands from equation (2.4). -/
def commonSpace (K : Matrix o o ℝ) (O A : Set o) :
    Submodule ℝ (EuclideanSpace ℝ o) :=
  ⨆ t : ℝ, commonSummand K O A t

theorem commonSummand_le_commonSummand_of_freeze {K : Matrix o o ℝ} {O A O' A' : Set o}
    (hO : O ⊆ O') (hA : A' ⊆ A) (hnew : O' \ O ⊆ A) (t : ℝ) :
    commonSummand K O A t ≤ commonSummand K O' A' t := by
  rintro v ⟨hv, hvO, hvA⟩
  refine ⟨fun i hi => hv i (fun h => hi (hO h)), ?_, fun i hi => hvA i (hA hi)⟩
  intro i hi
  by_cases h : i ∈ O
  · exact hvO i h
  · rw [hvA i (hnew ⟨hi, h⟩), hv i h, mul_zero]

theorem commonSpace_le_commonSpace_of_freeze {K : Matrix o o ℝ} {O A O' A' : Set o}
    (hO : O ⊆ O') (hA : A' ⊆ A) (hnew : O' \ O ⊆ A) :
    commonSpace K O A ≤ commonSpace K O' A' :=
  iSup_mono (commonSummand_le_commonSummand_of_freeze hO hA hnew)

variable {e : Type*} [Fintype e]

/-- A vector in the common summand is an eigenvector for each compatible
completion, with its original energy. -/
theorem commonSummand_le_eigenspace_oddSquare (B : Matrix e o ℝ) {O A : Set o}
    {a : o → ℝ} (hO : ∀ i ∈ O, a i = 1)
    (ha : ∀ i ∉ O, i ∉ A → a i = 0) (t : ℝ) :
    commonSummand (gram B) O A t ≤ eigenspace (oddSquare B a).toEuclideanLin t := by
  rintro v ⟨hv, hvO, hvA⟩
  have hdiag : diagonal (Real.sqrt ∘ a) *ᵥ (⇑v) = ⇑v := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ O
    · simp [hO i hi]
    · simp [hv i hi]
  apply mem_eigenspace_iff.mpr
  apply PiLp.ext
  intro i
  change (((diagonal (Real.sqrt ∘ a) * gram B) * diagonal (Real.sqrt ∘ a)) *ᵥ ⇑v) i =
    t * v i
  rw [← Matrix.mulVec_mulVec, hdiag, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  by_cases hi : i ∈ O
  · simpa [hO i hi] using hvO i hi
  · rw [hv i hi, mul_zero]
    by_cases hfree : i ∈ A
    · rw [show (gram B *ᵥ ⇑v) i = 0 from hvA i hfree, mul_zero]
    · simp [ha i hi hfree]

/-- The common space is invariant for every completion. -/
theorem oddSquare_preserves_commonSpace (B : Matrix e o ℝ) {O A : Set o}
    {a : o → ℝ} (hO : ∀ i ∈ O, a i = 1)
    (ha : ∀ i ∉ O, i ∉ A → a i = 0) :
    ∀ v ∈ commonSpace (gram B) O A, (oddSquare B a).toEuclideanLin v ∈
      commonSpace (gram B) O A := by
  suffices h : commonSpace (gram B) O A ≤
      (commonSpace (gram B) O A).comap (oddSquare B a).toEuclideanLin from h
  apply iSup_le
  intro t v hv
  change (oddSquare B a).toEuclideanLin v ∈ commonSpace (gram B) O A
  rw [mem_eigenspace_iff.mp (commonSummand_le_eigenspace_oddSquare B hO ha t hv)]
  exact Submodule.smul_mem _ _ (le_iSup (commonSummand (gram B) O A) t hv)

/-- The orthogonal complement is invariant for every completion. -/
theorem oddSquare_preserves_orthogonal_commonSpace (B : Matrix e o ℝ) {O A : Set o}
    {a : o → ℝ} (hO : ∀ i ∈ O, a i = 1)
    (ha : ∀ i ∉ O, i ∉ A → a i = 0) :
    ∀ v ∈ (commonSpace (gram B) O A)ᗮ, (oddSquare B a).toEuclideanLin v ∈
      (commonSpace (gram B) O A)ᗮ := by
  have hsym : (oddSquare B a).toEuclideanLin.IsSymmetric := by
    rw [oddSquare_eq_transpose_mul]
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  intro v hv
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  rw [← hsym]
  exact Submodule.inner_right_of_mem_orthogonal
    (oddSquare_preserves_commonSpace B hO ha u hu) hv

section Resolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invert the complementary restriction after orthogonal projection, and
return its result in the ambient space. -/
noncomputable def projectedInverse (U : Submodule ℝ E) (T : E →ₗ[ℝ] E)
    (hT : ∀ x ∈ Uᗮ, T x ∈ Uᗮ) (hbij : Function.Bijective (T.restrict hT)) : E →ₗ[ℝ] E :=
  Uᗮ.subtype ∘ₗ (LinearEquiv.ofBijective (T.restrict hT) hbij).symm.toLinearMap ∘ₗ
    Uᗮ.orthogonalProjectionOnto.toLinearMap

/-- The complementary inverse is a left inverse followed by the
complementary projection, including when the discarded block is singular. -/
theorem projectedInverse_apply (U : Submodule ℝ E) (T : E →ₗ[ℝ] E)
    (hU : ∀ x ∈ U, T x ∈ U) (hT : ∀ x ∈ Uᗮ, T x ∈ Uᗮ)
    (hbij : Function.Bijective (T.restrict hT)) (x : E) :
    projectedInverse U T hT hbij (T x) = Uᗮ.starProjection x := by
  let p := Uᗮ.orthogonalProjectionOnto x
  have hx : U.starProjection x + (p : E) = x :=
    U.starProjection_add_starProjection_orthogonal x
  have hu : T (U.starProjection x) ∈ (Uᗮ)ᗮ :=
    U.le_orthogonal_orthogonal (hU _ (U.starProjection_apply_mem x))
  have hp : Uᗮ.orthogonalProjectionOnto (T x) = T.restrict hT p := by
    rw [← hx, map_add, map_add, Uᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal hu, zero_add]
    exact Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (T.restrict hT p)
  change ((LinearEquiv.ofBijective (T.restrict hT) hbij).symm
    (Uᗮ.orthogonalProjectionOnto (T x)) : E) = (p : E)
  rw [hp]
  exact congrArg Subtype.val ((LinearEquiv.ofBijective (T.restrict hT) hbij).symm_apply_apply p)

end Resolvent

end QuantumPercolation.Finite
