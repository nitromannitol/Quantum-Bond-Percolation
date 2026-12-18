import QuantumPercolation.Finite.SpectralBasisDense
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Orthogonal union of dense Gram–Schmidt systems for distinct energies. -/
namespace QuantumPercolation.Finite
open Set Submodule Module.End InnerProductSpace TopologicalSpace
open scoped InnerProductSpace
noncomputable section

/-- Dense energy subspaces give an orthonormal system spanning precisely the
closed sum of the corresponding eigenspaces. The chosen vectors remain in
the specified dense subspaces, preserving finite-support qualifications. -/
theorem exists_spectral_orthonormal_basis {ι : Type} [Countable ι]
    {T : Waves ι →L[ℂ] Waves ι} (hT : IsSelfAdjoint T) (I : Set ℝ)
    (V : ℝ → Submodule ℂ (Waves ι))
    (hv : ∀ t ∈ I, (V t).topologicalClosure = eigenspace T.toLinearMap (t:ℂ)) :
    ∃ B : Set (Waves ι), Orthonormal ℂ (fun x : B => x.val) ∧
      (∀ x ∈ B, ∃ t ∈ I, x ∈ V t) ∧
      (Submodule.span ℂ B).topologicalClosure =
        (⨆ t ∈ I, eigenspace T.toLinearMap (t:ℂ)).topologicalClosure := by
  classical
  letI := waves_separableSpace ι
  choose B horth hsub hclosure using fun t => exists_orthonormal_dense_subset (V t)
  let U : Set (Waves ι) := ⋃ t ∈ I, B t
  have hmem (x : Waves ι) (hx : x ∈ U) : ∃ t ∈ I, x ∈ B t := by
    obtain ⟨t,ht,h⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨t,ht,h⟩
  have hU (x : Waves ι) (hx : x ∈ U) : ∃ t ∈ I, x ∈ V t := by
    obtain ⟨t,ht,hx'⟩ := hmem x hx
    exact ⟨t,ht,hsub t hx'⟩
  have heig (t : ℝ) (ht : t ∈ I) (x : Waves ι) (hx : x ∈ B t) :
      x ∈ eigenspace T.toLinearMap (t:ℂ) := by
    rw [← hv t ht]
    exact Submodule.le_topologicalClosure _ (hsub t hx)
  refine ⟨U,?_,hU,?_⟩
  · constructor
    · intro x
      obtain ⟨t,_,hx⟩ := hmem x.val x.property
      exact (horth t).1 ⟨x.val,hx⟩
    · intro x y hxy
      obtain ⟨t,ht,hx⟩ := hmem x.val x.property
      obtain ⟨s,hs,hy⟩ := hmem y.val y.property
      by_cases he : t = s
      · subst s
        exact (horth t).2 (show (⟨x.val,hx⟩ : B t) ≠ ⟨y.val,hy⟩ from
          fun h => hxy (Subtype.ext (congrArg (fun z : B t => z.val) h)))
      · exact hT.isSymmetric.orthogonalFamily_eigenspaces (Complex.ofReal_injective.ne he)
          ⟨x.val,heig t ht x.val hx⟩ ⟨y.val,heig s hs y.val hy⟩
  · apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨t,ht,hx'⟩ := hmem x hx
      have hle : eigenspace T.toLinearMap (t:ℂ) ≤
          ⨆ r ∈ I, eigenspace T.toLinearMap (r:ℂ) := le_iSup₂_of_le t ht le_rfl
      exact hle (heig t ht x hx')
    · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
      refine iSup₂_le fun t ht => ?_
      rw [← hv t ht, ← hclosure t]
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      intro x hx
      exact mem_iUnion₂.mpr ⟨t,ht,hx⟩

end
end QuantumPercolation.Finite
