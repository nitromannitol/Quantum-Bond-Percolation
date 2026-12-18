import QuantumPercolation.LocalProjection

/-! The equation after deactivating the free sites outside the cut. -/

namespace QuantumPercolation
open Matrix
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {S F : Set ι} {K : Matrix ι ι ℝ} {a w y f : ι → ℝ} {t : ℝ}

def cutActivation (S F : Set ι) (a : ι → ℝ) := (S ∪ F).indicator a

def cutSource (K : Matrix ι ι ℝ) (S : Set ι) (f w : ι → ℝ) :=
  S.indicator (f + K *ᵥ Sᶜ.indicator w)

omit [DecidableEq ι] in
theorem cut_source_row (K : Matrix ι ι ℝ) (f w : ι → ℝ) {i : ι} (hi : i ∈ S) :
    cutSource K S f w i + (K *ᵥ S.indicator w) i = f i + (K *ᵥ w) i := by
  rw [cutSource, Set.indicator_of_mem hi, Pi.add_apply, add_assoc, ← Pi.add_apply, ← mulVec_add,
    add_comm (Sᶜ.indicator w), Set.indicator_self_add_compl]

theorem cut_diagonal (hw : ∀ i ∈ S, w i = Real.sqrt (a i) * y i) :
    diagonal (Real.sqrt ∘ cutActivation S F a) *ᵥ S.indicator y = S.indicator w := by
  funext i
  rw [mulVec_diagonal]
  by_cases hi : i ∈ S
  · simp [hi,cutActivation,hw i hi]
  simp [hi]

theorem cut_matrix (hfree : ∀ i ∉ S, ∀ j ∈ S, K i j ≠ 0 → i ∉ F)
    (hw : ∀ i ∈ S, w i = Real.sqrt (a i) * y i)
    (he : ∀ i ∈ S, t * y i = Real.sqrt (a i) * (f i + (K *ᵥ w) i)) :
    (t • (1 : Matrix ι ι ℝ) - diagonal (Real.sqrt ∘ cutActivation S F a) * K *
      diagonal (Real.sqrt ∘ cutActivation S F a)) *ᵥ S.indicator y =
      (Real.sqrt ∘ cutActivation S F a) * cutSource K S f w := by
  rw [sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,cut_diagonal hw,← mulVec_mulVec]
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,Pi.mul_apply,Function.comp_apply]
  by_cases hi : i ∈ S
  · rw [Set.indicator_of_mem hi,he i hi,← cut_source_row K f w hi,
      cutActivation,Set.indicator_of_mem (Set.mem_union_left F hi)]
    ring
  by_cases hf : i ∈ F
  · have hk : (K *ᵥ S.indicator w) i = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ S
      · simp [show K i j = 0 by by_contra h; exact hfree i hi j hj h hf]
      simp [hj]
    simp [hi,hk,cutSource]
  simp [hi,hf,cutActivation,cutSource]

end
end QuantumPercolation
