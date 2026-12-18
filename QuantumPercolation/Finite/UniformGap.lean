import QuantumPercolation.Finite.Residual
import QuantumPercolation.Finite.WindowCounts

/-! The deterministic finite-dimensional step in the uniform gap lemma.
The finite-box event supplies the two counts and test-eigenvalue
separation. -/

namespace QuantumPercolation.Finite

open Matrix LinearMap Module.End
open scoped InnerProductSpace

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

/-- Equal strict counts at both endpoints of the interval, together with
separation across the single-site tests, put the entire completed spectral
window into the common space. -/
theorem spectralSubspace_oddSquare_le_commonSpace_of_two_counts (B : Matrix e o ℝ)
    (O A : Set o) (hdisj : Disjoint O A) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    (hsep : ∀ t ∈ Set.Ioc lo hi, HasEigenvalue (oddSquare B (binaryActivation O)).toEuclideanLin t →
      (∀ u ∈ Set.Ioc lo hi, HasEigenvalue (oddSquare B (binaryActivation O)).toEuclideanLin u → u = t) ∧
      (∀ i ∈ A, ∀ u ∈ Set.Ioc lo hi,
        HasEigenvalue (oddSquare B (Function.update (binaryActivation O) i 1)).toEuclideanLin u →
          u = t))
    (hcounts : ∀ a : o → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) →
      (∀ i ∈ O, a i = 1) → (∀ i ∉ O, i ∉ A → a i = 0) →
      (strictCountAbove (evenSquare B a) lo = strictCountAbove (evenSquare B (binaryActivation O)) lo ∧
        strictCountAbove (evenSquare B a) hi = strictCountAbove (evenSquare B (binaryActivation O)) hi))
    {a : o → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0) :
    spectralSubspace (oddSquare B a).toEuclideanLin (Set.Ioc lo hi) ≤ commonSpace (gram B) O A := by
  have hbase : ∀ i, 0 ≤ binaryActivation O i := by
    classical
    intro i
    unfold binaryActivation
    split_ifs <;> norm_num
  have hzero : (0 : ℝ) ∉ Set.Ioc lo hi := fun h => (not_lt_of_ge hlo) h.1
  have hdim (a : o → ℝ) (ha : ∀ i, 0 ≤ a i) :
      Module.finrank ℝ (spectralSubspace (oddSquare B a).toEuclideanLin (Set.Ioc lo hi)) =
        strictCountAbove (evenSquare B a) lo - strictCountAbove (evenSquare B a) hi := by
    rw [finrank_spectralSubspace_oddSquare_eq_evenSquare B ha hzero]
    apply finrank_spectralSubspace_Ioc_eq_counts _ _ hhi
    rw [evenSquare_eq_mul_transpose B ha, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  have hdim_eq (a : o → ℝ) (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
      (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0) :
      Module.finrank ℝ (spectralSubspace (oddSquare B a).toEuclideanLin (Set.Ioc lo hi)) =
        Module.finrank ℝ (spectralSubspace (oddSquare B (binaryActivation O)).toEuclideanLin
          (Set.Ioc lo hi)) := by
    obtain ⟨hl, hh⟩ := hcounts a ha ha' hO hA
    rw [hdim a ha, hdim _ hbase, hl, hh]
  by_cases hex : ∃ t ∈ Set.Ioc lo hi, HasEigenvalue (oddSquare B (binaryActivation O)).toEuclideanLin t
  · obtain ⟨t, ht, heig⟩ := hex
    obtain ⟨huniq, htests⟩ := hsep t ht heig
    exact spectralSubspace_oddSquare_le_commonSpace ht (ne_of_gt (hlo.trans_lt ht.1)) hdisj
      huniq htests hdim_eq ha ha' hO hA
  · have he : spectralSubspace (oddSquare B (binaryActivation O)).toEuclideanLin (Set.Ioc lo hi) = ⊥ := by
      apply le_bot_iff.mp
      apply iSup_le
      intro t
      rw [Module.End.hasEigenvalue_iff.not_left.mp (fun h => hex ⟨t.val, t.property, h⟩)]
    have hh := hdim_eq a ha ha' hO hA
    rw [he, finrank_bot] at hh
    have hz := Submodule.eq_of_le_of_finrank_le (bot_le : ⊥ ≤
      spectralSubspace (oddSquare B a).toEuclideanLin (Set.Ioc lo hi)) (by rw [hh, finrank_bot])
    rw [← hz]
    exact bot_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A discarded window around z gives a controlled inverse for nearby
levels on the complementary invariant space. -/
theorem exists_inverse_norm_le_on_orthogonal_of_window {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {U : Submodule ℝ E}
    (hU : ∀ u ∈ Uᗮ, T u ∈ Uᗮ)
    {s : Set ℝ} (hs : spectralSubspace T s ≤ U) {z t r : ℝ}
    (hr : 0 < r) (ht : |t - z| ≤ r / 2)
    (hball : ∀ x, |x - z| < r → x ∈ s) :
    ∃ e : Uᗮ ≃ₗ[ℝ] Uᗮ, e.toLinearMap = t • LinearMap.id - T.restrict hU ∧
      ‖e.symm.toLinearMap.toContinuousLinearMap‖ ≤ (r / 2)⁻¹ := by
  let T' := T.restrict hU
  have hT' : T'.IsSymmetric := hT.restrict_invariant hU
  have hgap (i : Fin (Module.finrank ℝ Uᗮ)) : r ≤ |hT'.eigenvalues rfl i - z| := by
    by_contra! hg
    let μ := hT'.eigenvalues rfl i
    let v := hT'.eigenvectorBasis rfl i
    have hv : (v : E) ∈ eigenspace T μ := by
      apply mem_eigenspace_iff.mpr
      exact congrArg Subtype.val (hT'.apply_eigenvectorBasis rfl i)
    have hvin : (v : E) ∈ U := hs (eigenspace_le_spectralSubspace T (hball μ hg) hv)
    have hzero := inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hvin v.property)
    have hvzero : v = 0 := Subtype.ext hzero
    have hvnorm : ‖v‖ = 1 := (hT'.eigenvectorBasis rfl).orthonormal.1 i
    simp [hvzero] at hvnorm
  have hshift (i : Fin (Module.finrank ℝ Uᗮ)) : r / 2 ≤ |hT'.eigenvalues rfl i - t| := by
    have htri := abs_sub_le (hT'.eigenvalues rfl i) t z
    linarith [hgap i]
  apply exists_inverse_norm_le_of_residual_bound _ (half_pos hr)
  intro v
  change (r / 2) * ‖v‖ ≤ ‖t • v - T' v‖
  rw [norm_sub_rev]
  exact mul_norm_le_norm_residual hT' (half_pos hr).le hshift v

end QuantumPercolation.Finite
