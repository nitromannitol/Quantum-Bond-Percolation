import QuantumPercolation.Finite.Persistence

/-! Spectral windows and persistence of the whole window subspace. -/

namespace QuantumPercolation.Finite

open LinearMap Module.End

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The span of all eigenspaces whose energies belong to the window. -/
def spectralSubspace (T : E →ₗ[ℝ] E) (s : Set ℝ) : Submodule ℝ E :=
  ⨆ t : s, eigenspace T t.val

omit [FiniteDimensional ℝ E] in
theorem eigenspace_le_spectralSubspace (T : E →ₗ[ℝ] E) {s : Set ℝ} {t : ℝ} (ht : t ∈ s) :
    eigenspace T t ≤ spectralSubspace T s :=
  le_iSup (fun t : s => eigenspace T t.val) ⟨t, ht⟩

omit [FiniteDimensional ℝ E] in
theorem spectralSubspace_eq_eigenspace_of_unique (T : E →ₗ[ℝ] E)
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (h : ∀ u ∈ s, HasEigenvalue T u → u = t) :
    spectralSubspace T s = eigenspace T t := by
  apply le_antisymm (iSup_le fun u => ?_) (eigenspace_le_spectralSubspace T ht)
  by_cases hu : HasEigenvalue T u.val
  · rw [h u.val u.prop hu]
  · rw [Module.End.hasEigenvalue_iff.not_left.mp hu]
    exact bot_le

theorem spectralSubspace_eq_span (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (s : Set ℝ) :
    spectralSubspace T s =
      Submodule.span ℝ (Set.range (fun i : {i : Fin (Module.finrank ℝ E) |
        hT.eigenvalues rfl i ∈ s} => hT.eigenvectorBasis rfl i.val)) := by
  classical
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let U := Submodule.span ℝ (Set.range (fun i : {i : Fin (Module.finrank ℝ E) |
    hT.eigenvalues rfl i ∈ s} => b i.val))
  change spectralSubspace T s = U
  apply le_antisymm
  · apply iSup_le
    intro t v hv
    have hcoeff (i : Fin (Module.finrank ℝ E)) (hi : hT.eigenvalues rfl i ∉ s) :
        b.repr v i = 0 := by
      have heq := congrArg (fun x : E => b.repr x i) (mem_eigenspace_iff.mp hv)
      rw [show b.repr (T v) i = hT.eigenvalues rfl i * b.repr v i from
        hT.eigenvectorBasis_apply_self_apply rfl v i, map_smul] at heq
      change hT.eigenvalues rfl i * b.repr v i = t.val * b.repr v i at heq
      have hne : hT.eigenvalues rfl i ≠ t.val := fun h => hi (h.symm ▸ t.property)
      exact (mul_eq_zero.mp (show (hT.eigenvalues rfl i - t.val) * b.repr v i = 0 by
        rw [sub_mul, heq, sub_self])).resolve_left (sub_ne_zero.mpr hne)
    have hsum : ∑ i, b.repr v i • b i ∈ U := by
      apply Submodule.sum_mem
      intro i _
      by_cases hi : hT.eigenvalues rfl i ∈ s
      · exact Submodule.smul_mem U _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [hcoeff i hi, zero_smul]
        exact U.zero_mem
    rwa [b.sum_repr_symm, b.repr.symm_apply_apply] at hsum
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact eigenspace_le_spectralSubspace T i.prop
      (mem_eigenspace_iff.mpr (hT.apply_eigenvectorBasis rfl i.val))

open scoped Classical in
theorem finrank_spectralSubspace (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (s : Set ℝ) :
    Module.finrank ℝ (spectralSubspace T s) =
      Fintype.card {i : Fin (Module.finrank ℝ E) | hT.eigenvalues rfl i ∈ s} := by
  rw [spectralSubspace_eq_span T hT s]
  exact finrank_span_eq_card ((hT.eigenvectorBasis rfl).toBasis.linearIndependent.comp
    Subtype.val Subtype.val_injective)

/-- Given the same spectral window dimension, the surviving common
eigenspace exhausts the completed window. -/
theorem spectralSubspace_eq_of_common_eigenspace {T : E →ₗ[ℝ] E} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) {U : Submodule ℝ E} (hU : U ≤ eigenspace T t)
    (hcount : Module.finrank ℝ (spectralSubspace T s) = Module.finrank ℝ U) :
    spectralSubspace T s = U :=
  (Submodule.eq_of_le_of_finrank_le (hU.trans (eigenspace_le_spectralSubspace T ht))
    hcount.le).symm

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

open Matrix

/-- The single-activation tests and the constant window count force all
completed-window eigenvectors into the common space. The uniqueness
hypotheses express the eigenvalue separation step for the binary tests. -/
theorem spectralSubspace_oddSquare_le_commonSpace {B : Matrix e o ℝ} {O A : Set o}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hnt : t ≠ 0) (hdisj : Disjoint O A)
    (hbase : ∀ u ∈ s, HasEigenvalue (oddSquare B (binaryActivation O)).toEuclideanLin u → u = t)
    (hupdate : ∀ i ∈ A, ∀ u ∈ s,
      HasEigenvalue (oddSquare B (Function.update (binaryActivation O) i 1)).toEuclideanLin u →
        u = t)
    (hcounts : ∀ a : o → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) →
      (∀ i ∈ O, a i = 1) → (∀ i ∉ O, i ∉ A → a i = 0) →
      Module.finrank ℝ (spectralSubspace (oddSquare B a).toEuclideanLin s) =
        Module.finrank ℝ (spectralSubspace (oddSquare B (binaryActivation O)).toEuclideanLin s))
    {a : o → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0) :
    spectralSubspace (oddSquare B a).toEuclideanLin s ≤ commonSpace (gram B) O A := by
  have h0 : ∀ j, 0 ≤ binaryActivation O j := by
    classical
    intro j
    simp only [binaryActivation]
    split_ifs <;> norm_num
  have h1 : ∀ j, binaryActivation O j ≤ 1 := by
    classical
    intro j
    simp only [binaryActivation]
    split_ifs <;> norm_num
  have hB := spectralSubspace_eq_eigenspace_of_unique _ ht hbase
  have htests (i : o) (hi : i ∈ A) :
      Module.finrank ℝ (eigenspace (evenSquare B (Function.update (binaryActivation O) i 1)).toEuclideanLin t) =
        Module.finrank ℝ (eigenspace (evenSquare B (binaryActivation O)).toEuclideanLin t) := by
    have ha0 : ∀ j, 0 ≤ Function.update (binaryActivation O) i 1 j := by
      intro j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne, h0]
    have ha1 : ∀ j, Function.update (binaryActivation O) i 1 j ≤ 1 := by
      intro j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne, h1]
    have haO : ∀ j ∈ O, Function.update (binaryActivation O) i 1 j = 1 := by
      intro j hj
      have hji : j ≠ i := fun h => Set.disjoint_left.mp hdisj (h ▸ hj) hi
      simp [Function.update_of_ne hji, binaryActivation, hj]
    have haA : ∀ j ∉ O, j ∉ A → Function.update (binaryActivation O) i 1 j = 0 := by
      intro j hj hj'
      have hji : j ≠ i := fun h => hj' (h.symm ▸ hi)
      simp [Function.update_of_ne hji, binaryActivation, hj]
    have hc := hcounts _ ha0 ha1 haO haA
    rw [spectralSubspace_eq_eigenspace_of_unique _ ht (hupdate i hi), hB] at hc
    rwa [← finrank_eigenspace_oddSquare_eq_evenSquare B ha0 hnt,
      ← finrank_eigenspace_oddSquare_eq_evenSquare B h0 hnt]
  have hcommon := eigenspace_binary_oddSquare_le_commonSummand B O A hnt hdisj htests
  have hpersist := hcommon.trans (commonSummand_le_eigenspace_oddSquare B hO hA t)
  have hc := hcounts a ha ha' hO hA
  rw [hB] at hc
  rw [spectralSubspace_eq_of_common_eigenspace ht hpersist hc]
  exact hcommon.trans (le_iSup (commonSummand (gram B) O A) t)

end QuantumPercolation.Finite
