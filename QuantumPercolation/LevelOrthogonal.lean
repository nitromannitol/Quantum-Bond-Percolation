import QuantumPercolation.Finite.ProjectionLocality

/-! A level of a coordinate is orthogonal to every eigenvector vanishing there. -/
namespace QuantumPercolation
open Matrix Module.End Finite
open scoped InnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Matrix ι ι ℝ} {x : ι} {s : Finset ℝ} {v : ℝ → EuclideanSpace ℝ ι}

theorem level_inner_zero (hm : M.toEuclideanLin.IsSymmetric)
    (he : ∀ t, M.toEuclideanLin (v t) = t • v t)
    (hs : ∑ t ∈ s, v t = EuclideanSpace.single x 1)
    {t : ℝ} (ht : t ∈ s) {u : EuclideanSpace ℝ ι} {r : ℝ}
    (hu : M.toEuclideanLin u = r • u) (hx : u x = 0) :
    inner ℝ u (v t) = 0 := by
  have hz (a : ℝ) (ha : a ≠ r) : inner ℝ u (v a) = 0 := by
    have h := hm u (v a)
    rw [hu,he,real_inner_smul_left,real_inner_smul_right] at h
    exact (mul_eq_zero.mp (show (a-r)*inner ℝ u (v a) = 0 by
      rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr ha)
  by_cases h : t = r
  · subst r
    have hh : inner ℝ u (∑ a ∈ s, v a) = 0 := by
      rw [hs]
      simp [EuclideanSpace.inner_single_right,hx]
    rw [inner_sum,Finset.sum_eq_single_of_mem t ht (fun a _ ha => hz a ha)] at hh
    exact hh
  exact hz t h

theorem projection_level_zero {κ : Type} {K : Matrix ι ι ℝ}
    {O A : Set ι} {label : ι → κ}
    (hsplit : ∀ r, commonSummand K O A r =
      ⨆ b, commonSummand K (O ∩ {i | label i = b}) A r)
    (hU : commonSpace K O A = ⨆ b, commonSpace K (O ∩ {i | label i = b}) A)
    (hsub : ∀ r, commonSummand K O A r ≤ eigenspace M.toEuclideanLin r)
    (hm : M.toEuclideanLin.IsSymmetric)
    (he : ∀ t, M.toEuclideanLin (v t) = t • v t)
    (hs : ∑ t ∈ s, v t = EuclideanSpace.single x 1)
    {t : ℝ} (ht : t ∈ s) {j : ι} (hj : x ∉ O ∩ {i | label i = label j}) :
    ((commonSpace K O A).starProjection (v t)) j = 0 := by
  let W := commonSpace K (O ∩ {i | label i = label j}) A
  have hv : v t ∈ Wᗮ := by
    unfold W
    rw [commonSpace,← Submodule.iInf_orthogonal]
    apply (Submodule.mem_iInf _).mpr
    intro r u hu
    have hu' : u ∈ commonSummand K O A r := by
      rw [hsplit]
      exact le_iSup (fun b => commonSummand K (O ∩ {i | label i = b}) A r) (label j) hu
    exact level_inner_zero hm he hs ht (mem_eigenspace_iff.mp (hsub r hu')) (hu.1 x hj)
  have h := hv _ (W.starProjection_apply_mem (EuclideanSpace.single j 1))
  unfold W at h
  rw [← commonSpace_starProjection_single_eq_of_labels hU j,
    Submodule.inner_starProjection_left_eq_right] at h
  simpa [EuclideanSpace.inner_single_left] using h

end QuantumPercolation
