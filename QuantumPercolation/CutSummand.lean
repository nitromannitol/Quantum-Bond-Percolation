import QuantumPercolation.Finite.CommonBlocks

/-! Cutting the common summands without breaking a free-row constraint. -/

namespace QuantumPercolation
open Matrix Finite
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {K : Matrix ι ι ℝ} {O A S : Set ι} {t : ℝ}

theorem cut_summand (hb : ∀ i ∈ O, ∀ j ∈ O, K i j ≠ 0 → (i ∈ S ↔ j ∈ S))
    (hf : ∀ i ∈ A, ∀ j ∈ O, ∀ k ∈ O, K i j ≠ 0 → K i k ≠ 0 → (j ∈ S ↔ k ∈ S))
    {v : EuclideanSpace ℝ ι} (hv : v ∈ commonSummand K O A t) :
    WithLp.toLp 2 (S.indicator (⇑v)) ∈ commonSummand K (O ∩ S) (A ∪ (O \ S)) t := by
  classical
  let w := S.indicator (⇑v)
  have he (i : ι) (h : ∀ j ∈ O, K i j ≠ 0 → j ∈ S) :
      (K *ᵥ w) i = (K *ᵥ ⇑v) i := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ O
    · by_cases hn : K i j = 0
      · simp [hn]
      · rw [show w j = v j from Set.indicator_of_mem (h j hj hn) _]
    simp [w,Set.indicator,hv.1 j hj]
  have hz (i : ι) (h : ∀ j ∈ O, K i j ≠ 0 → j ∉ S) : (K *ᵥ w) i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ O
    · by_cases hn : K i j = 0
      · simp [hn]
      · simp [w,h j hj hn]
    simp [w,Set.indicator,hv.1 j hj]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change w i = 0
    by_cases h : i ∈ S
    · exact (Set.indicator_of_mem h _).trans (hv.1 i fun ho => hi ⟨ho,h⟩)
    exact Set.indicator_of_notMem h _
  · rintro i ⟨ho,hs⟩
    change (K *ᵥ w) i = t * w i
    rw [he i (fun j hj hk => (hb i ho j hj hk).mp hs),show w i = v i from Set.indicator_of_mem hs _]
    exact hv.2.1 i ho
  · rintro i (hi|⟨hi,hs⟩)
    · by_cases h : ∃ j ∈ O, K i j ≠ 0 ∧ j ∈ S
      · obtain ⟨j,hj,hk,hs⟩ := h
        exact (he i fun k hko hne => (hf i hi j hj k hko hk hne).mp hs).trans (hv.2.2 i hi)
      · exact hz i fun j hj hk hs => h ⟨j,hj,hk,hs⟩
    · exact hz i fun j hj hk hs' => hs ((hb i hi j hj hk).mpr hs')

end QuantumPercolation
