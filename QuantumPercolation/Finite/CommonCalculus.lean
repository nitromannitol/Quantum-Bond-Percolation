import QuantumPercolation.BoxLevels
import QuantumPercolation.Finite.ProjectionLocality
import QuantumPercolation.Finite.CompletionGap
import QuantumPercolation.Finite.Persistence

/-! The finite spectral calculus preserves every frozen component of
the common subspace, including repeated eigenvalues (Section 2.2). -/
namespace QuantumPercolation.Finite
open Matrix Module.End InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {o : Type} [Fintype o] [DecidableEq o]

/-- The finite real functional calculus of a Hermitian matrix, defined in
its orthonormal eigenbasis. Equal eigenvalues receive the same multiplier. -/
def finiteSpectralFunction (M : Matrix o o ℝ) (hM : M.IsHermitian) (f : ℝ → ℝ) :
    EuclideanSpace ℝ o →ₗ[ℝ] EuclideanSpace ℝ o :=
  ∑ i : o, f (hM.eigenvalues i) •
    (rankOne ℝ (hM.eigenvectorBasis i) (hM.eigenvectorBasis i)).toLinearMap

theorem finiteSpectralFunction_apply (M : Matrix o o ℝ) (hM : M.IsHermitian)
    (f : ℝ → ℝ) (v : EuclideanSpace ℝ o) :
    finiteSpectralFunction M hM f v =
      ∑ i : o, f (hM.eigenvalues i) • ((hM.eigenvectorBasis.repr v i) • hM.eigenvectorBasis i) := by
  simp only [finiteSpectralFunction, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, rankOne_apply, OrthonormalBasis.repr_apply_apply]

/-- The same operator is the sum of scalar multipliers times the full
projection at each distinct level, using the existing levelVector. -/
theorem finiteSpectralFunction_eq_levels (M : Matrix o o ℝ) (hM : M.IsHermitian)
    (f : ℝ → ℝ) (v : EuclideanSpace ℝ o) :
    finiteSpectralFunction M hM f v = ∑ t ∈ levels hM, f t • levelVector hM v t := by
  rw [finiteSpectralFunction_apply]
  calc
    _ = ∑ t ∈ levels hM, ∑ i ∈ Finset.univ.filter (fun i => hM.eigenvalues i = t),
        f (hM.eigenvalues i) • ((hM.eigenvectorBasis.repr v i) • hM.eigenvectorBasis i) := by
      symm
      unfold levels
      rw [Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem hM.eigenvalues)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [levelVector,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]

/-- On any eigenvector the finite spectral function acts by its scalar
value at the corresponding energy. -/
theorem finiteSpectralFunction_eigen (M : Matrix o o ℝ) (hM : M.IsHermitian)
    (f : ℝ → ℝ) {t : ℝ} {v : EuclideanSpace ℝ o}
    (hv : M.toEuclideanLin v = t • v) : finiteSpectralFunction M hM f v = f t • v := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hzero (i : o) (hi : hM.eigenvalues i ≠ t) : hM.eigenvectorBasis.repr v i = 0 := by
    have he : M.toEuclideanLin (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i := by
      apply PiLp.ext
      intro j
      exact congrFun (hM.mulVec_eigenvectorBasis i) j
    have h := hsym (hM.eigenvectorBasis i) v
    rw [he,hv,real_inner_smul_left,real_inner_smul_right] at h
    rw [OrthonormalBasis.repr_apply_apply]
    exact (mul_eq_zero.mp (show (hM.eigenvalues i-t)*inner ℝ (hM.eigenvectorBasis i) v = 0 by
      rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hi)
  rw [finiteSpectralFunction_apply]
  calc
    _ = ∑ i : o, f t • ((hM.eigenvectorBasis.repr v i) • hM.eigenvectorBasis i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : hM.eigenvalues i = t
      · rw [hi]
      · rw [hzero i hi,zero_smul,smul_zero,smul_zero]
    _ = _ := by rw [← Finset.smul_sum, hM.eigenvectorBasis.sum_repr]

variable {e : Type} [Fintype e]

/-- Common summands at distinct energies are orthogonal. Together with
commonSpace's supremum definition this is the orthogonal direct sum. -/
theorem commonSummand_pairwise_isOrtho (B : Matrix e o ℝ) (O A : Set o) :
    Pairwise (fun t s : ℝ => commonSummand (gram B) O A t ⟂ commonSummand (gram B) O A s) := by
  let a := binaryActivation O
  have hO (i : o) (hi : i ∈ O) : a i = 1 := by simp [a,binaryActivation,hi]
  have hA (i : o) (hi : i ∉ O) (_ : i ∉ A) : a i = 0 := by simp [a,binaryActivation,hi]
  intro t s hts u hu v hv
  exact (oddSquare_isSymmetric B a).orthogonalFamily_eigenspaces hts.symm
    ⟨v,commonSummand_le_eigenspace_oddSquare B hO hA s hv⟩
    ⟨u,commonSummand_le_eigenspace_oddSquare B hO hA t hu⟩

/-- On the common space the finite functional calculus is independent
of all free continuous activations. -/
theorem finiteSpectralFunction_eq_on_commonSpace (B : Matrix e o ℝ) (O A : Set o)
    {a a' : o → ℝ} (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hO' : ∀ i ∈ O, a' i = 1) (hA' : ∀ i ∉ O, i ∉ A → a' i = 0)
    (hM : (oddSquare B a).IsHermitian) (hM' : (oddSquare B a').IsHermitian)
    (f : ℝ → ℝ) {v : EuclideanSpace ℝ o} (hv : v ∈ commonSpace (gram B) O A) :
    finiteSpectralFunction (oddSquare B a) hM f v = finiteSpectralFunction (oddSquare B a') hM' f v := by
  have hker : commonSpace (gram B) O A ≤
      (finiteSpectralFunction (oddSquare B a) hM f - finiteSpectralFunction (oddSquare B a') hM' f).ker := by
    apply iSup_le
    intro t u hu
    change finiteSpectralFunction (oddSquare B a) hM f u -
      finiteSpectralFunction (oddSquare B a') hM' f u = 0
    rw [finiteSpectralFunction_eigen _ _ _ (mem_eigenspace_iff.mp
      (commonSummand_le_eigenspace_oddSquare B hO hA t hu)),
      finiteSpectralFunction_eigen _ _ _ (mem_eigenspace_iff.mp
      (commonSummand_le_eigenspace_oddSquare B hO' hA' t hu)),sub_self]
  exact sub_eq_zero.mp (hker hv)

/-- For an arbitrary label decomposition of the common eigenspaces,
the finite calculus of every compatible completion preserves each label. -/
theorem finiteSpectralFunction_preserves_commonLabel {c : Type}
    (B : Matrix e o ℝ) {O A : Set o} (label : o → c)
    (hsplit : ∀ t, commonSummand (gram B) O A t =
      ⨆ b, commonSummand (gram B) (O ∩ {i | label i = b}) A t)
    {a : o → ℝ} (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hM : (oddSquare B a).IsHermitian) (f : ℝ → ℝ) (b : c) :
    ∀ v ∈ commonSpace (gram B) (O ∩ {i | label i = b}) A,
      finiteSpectralFunction (oddSquare B a) hM f v ∈ commonSpace (gram B) (O ∩ {i | label i = b}) A := by
  let V := commonSpace (gram B) (O ∩ {i | label i = b}) A
  suffices V ≤ V.comap (finiteSpectralFunction (oddSquare B a) hM f) from this
  apply iSup_le
  intro t u hu
  have hU : u ∈ commonSummand (gram B) O A t := by
    rw [hsplit t]
    exact le_iSup (fun b => commonSummand (gram B) (O ∩ {i | label i = b}) A t) b hu
  have he := mem_eigenspace_iff.mp (commonSummand_le_eigenspace_oddSquare B hO hA t hU)
  change finiteSpectralFunction (oddSquare B a) hM f u ∈ V
  rw [finiteSpectralFunction_eigen _ _ _ he]
  have hle : commonSummand (gram B) (O ∩ {i | label i = b}) A t ≤ V :=
    le_iSup (commonSummand (gram B) (O ∩ {i | label i = b}) A) t
  exact Submodule.smul_mem V _ (hle hu)

/-- Specialize the calculus invariance to the distance-two frozen
components of a range-one Gram matrix. -/
theorem finiteSpectralFunction_preserves_frozenComponent
    (B : Matrix e o ℝ) (dist : o → o → ℕ) (F O A : Set o)
    (hOF : O ⊆ F) (hsymm : ∀ i j, dist i j = dist j i)
    (htri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hrange : ∀ i j, gram B i j ≠ 0 → dist i j ≤ 1)
    {a : o → ℝ} (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hM : (oddSquare B a).IsHermitian) (f : ℝ → ℝ)
    (b : Option (FrozenComponent dist F)) :
    ∀ v ∈ commonSpace (gram B) (O ∩ {i | frozenLabel dist F i = b}) A,
      finiteSpectralFunction (oddSquare B a) hM f v ∈
        commonSpace (gram B) (O ∩ {i | frozenLabel dist F i = b}) A := by
  classical
  letI : Finite (FrozenComponent dist F) := inferInstanceAs (Finite (Quotient _))
  letI : Fintype (Option (FrozenComponent dist F)) := Fintype.ofFinite _
  apply finiteSpectralFunction_preserves_commonLabel B (frozenLabel dist F) _ hO hA hM f b
  intro t
  apply commonSummand_eq_iSup_labels
  · intro i hi j hj hne
    exact frozenLabel_eq_of_dist_le_two (hOF hi) (hOF hj) ((hrange i j hne).trans (by decide))
  · intro i _ j hj k hk hij hik
    have hji : dist j i ≤ 1 := (hsymm j i).le.trans (hrange i j hij)
    exact frozenLabel_eq_of_dist_le_two (hOF hj) (hOF hk)
      ((htri j i k).trans (Nat.add_le_add hji (hrange i k hik)))

/-- The common-space part of the finite functional-calculus column vanishes
outside the occupied sites of the source's frozen component. -/
theorem finiteSpectralFunction_commonColumn_eq_zero_of_frozenComponent
    (B : Matrix e o ℝ) (dist : o → o → ℕ) (F O A : Set o)
    (hOF : O ⊆ F) (hsymm : ∀ i j, dist i j = dist j i)
    (htri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hrange : ∀ i j, gram B i j ≠ 0 → dist i j ≤ 1)
    {a : o → ℝ} (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hM : (oddSquare B a).IsHermitian) (f : ℝ → ℝ) {i j : o}
    (hi : i ∉ O ∩ {x | frozenLabel dist F x = frozenLabel dist F j}) :
    (finiteSpectralFunction (oddSquare B a) hM f
      ((commonSpace (gram B) O A).starProjection (EuclideanSpace.single j 1))) i = 0 := by
  rw [commonSpace_starProjection_single_eq_of_labels
    (commonSpace_eq_iSup_frozenComponents _ _ _ _ _ hOF hsymm htri hrange) j]
  have hv := finiteSpectralFunction_preserves_frozenComponent B dist F O A
    hOF hsymm htri hrange hO hA hM f (frozenLabel dist F j)
    ((commonSpace (gram B) (O ∩ {x | frozenLabel dist F x = frozenLabel dist F j}) A).starProjection
      (EuclideanSpace.single j 1)) (Submodule.starProjection_apply_mem _ _)
  exact commonSpace_apply_eq_zero hv hi

/-- Actual lattice-star version of the common spectral column locality. -/
theorem star_finiteSpectralFunction_commonColumn_eq_zero {d : ℕ}
    (Q : Finset (OddSite d)) (b : StarPatterns d) (F O A : Set Q) (hOF : O ⊆ F)
    {a : Q → ℝ} (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hM : (oddSquare (starIncidence Q b) a).IsHermitian) (f : ℝ → ℝ) {i j : Q}
    (hi : i ∉ O ∩ {x | frozenLabel (fun u v : Q => oddDistance u.val v.val) F x =
      frozenLabel (fun u v : Q => oddDistance u.val v.val) F j}) :
    (finiteSpectralFunction (oddSquare (starIncidence Q b) a) hM f
      ((commonSpace (gram (starIncidence Q b)) O A).starProjection (EuclideanSpace.single j 1))) i = 0 :=
  finiteSpectralFunction_commonColumn_eq_zero_of_frozenComponent (starIncidence Q b)
    (fun u v : Q => oddDistance u.val v.val) F O A hOF
    (fun _ _ => cellDist_comm _ _) (fun _ _ _ => cellDist_triangle _ _ _)
    (fun _ _ h => cellDist_le_one_of_starGram_ne_zero Q b h) hO hA hM f hi

end
end QuantumPercolation.Finite
