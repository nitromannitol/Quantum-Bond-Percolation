import QuantumPercolation.Operator
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Metrizable.Basic

/-! Dense orthonormal sets inside nonclosed submodules, using finite
Gram–Schmidt combinations of countable dense generators. -/
namespace QuantumPercolation.Finite
open Set Submodule TopologicalSpace InnerProductSpace
open scoped InnerProductSpace
noncomputable section

/-- The finite coordinate vectors have dense linear span in ℓ². -/
theorem closure_span_delta (ι : Type) [DecidableEq ι] :
    (Submodule.span ℂ (Set.range (delta : ι → Waves ι))).topologicalClosure = ⊤ := by
  classical
  let W := Submodule.span ℂ (Set.range (delta : ι → Waves ι))
  have hbot : Wᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    rw [Submodule.mem_bot]
    apply lp.ext
    funext i
    change w i = 0
    rw [← inner_delta]
    exact (mem_orthogonal W w).mp hw (delta i) (subset_span ⟨i,rfl⟩)
  rw [← W.orthogonal_orthogonal_eq_closure, hbot, bot_orthogonal_eq_top]

/-- Countable coordinate ℓ² is separable, by its countable dense span. -/
theorem waves_separableSpace (ι : Type) [Countable ι] : SeparableSpace (Waves ι) := by
  classical
  have hs : IsSeparable (Submodule.span ℂ (Set.range (delta : ι → Waves ι)) : Set (Waves ι)) :=
    (Set.countable_range _).isSeparable.span
  have h := hs.closure
  rw [← Submodule.topologicalClosure_coe, closure_span_delta, Submodule.top_coe] at h
  exact isSeparable_univ_iff.mp h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [SeparableSpace E]

/-- A separable, possibly nonclosed complex inner-product subspace contains
an orthonormal set whose closed span equals its closure. In particular,
if the subspace consists of finitely supported vectors, all members of the
orthonormal set are finitely supported as well. -/
theorem exists_orthonormal_dense_subset (V : Submodule ℂ E) :
    ∃ B : Set E, Orthonormal ℂ (fun x : B => x.val) ∧ B ⊆ V ∧
      (Submodule.span ℂ B).topologicalClosure = V.topologicalClosure := by
  classical
  letI : SeparableSpace V := (IsSeparable.of_separableSpace (V : Set E)).separableSpace
  let f : ℕ → E := fun j => (denseSeq V j).val
  let g := gramSchmidtNormed ℂ f
  let B : Set E := Set.range g \ {0}
  have hg : Submodule.span ℂ (Set.range g) = Submodule.span ℂ (Set.range f) :=
    (span_gramSchmidtNormed_range (𝕜 := ℂ) f).trans (span_gramSchmidt ℂ f)
  have hspan : Submodule.span ℂ (Set.range f) ≤ V := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    exact (denseSeq V j).property
  have hB : B ⊆ V := fun x hx => hspan (hg ▸ subset_span hx.1)
  refine ⟨B,?_,hB,?_⟩
  · have horth := gramSchmidtNormed_orthonormal' (𝕜 := ℂ) f
    constructor
    · intro x
      obtain ⟨j,hj⟩ := x.property.1
      have hn : g j ≠ 0 := fun h => x.property.2 (hj ▸ h)
      change ‖x.val‖ = 1
      rw [← hj]
      exact horth.1 ⟨j,hn⟩
    · intro x y hxy
      obtain ⟨i,hi⟩ := x.property.1
      obtain ⟨j,hj⟩ := y.property.1
      have hni : g i ≠ 0 := fun h => x.property.2 (hi ▸ h)
      have hnj : g j ≠ 0 := fun h => y.property.2 (hj ▸ h)
      have hij : i ≠ j := fun h => hxy (Subtype.ext (hi.symm.trans (h ▸ hj)))
      have h := horth.2 (show (⟨i,hni⟩ : {i | g i ≠ 0}) ≠ ⟨j,hnj⟩ from
        fun e => hij (congrArg Subtype.val e))
      change inner ℂ x.val y.val = 0
      rw [← hi, ← hj]
      exact h
  · have hspanB : Submodule.span ℂ B = Submodule.span ℂ (Set.range g) := by
      apply le_antisymm (span_mono Set.sdiff_subset)
      apply span_le.mpr
      intro x hx
      by_cases h : x = 0
      · rw [h]
        exact zero_mem _
      · exact subset_span ⟨hx,h⟩
    rw [hspanB,hg]
    apply le_antisymm (Submodule.topologicalClosure_mono hspan)
    apply Submodule.topologicalClosure_minimal _
    · intro x hx
      have hd := (continuous_subtype_val (p := (· ∈ V))).range_subset_closure_image_dense
        (denseRange_denseSeq V)
      have he : (Subtype.val : V → E) '' Set.range (denseSeq V) = Set.range f := by
        rw [← Set.range_comp]
        rfl
      rw [he] at hd
      exact (closure_mono subset_span) (hd ⟨⟨x,hx⟩,rfl⟩)
    · exact Submodule.isClosed_topologicalClosure _

end
end QuantumPercolation.Finite
