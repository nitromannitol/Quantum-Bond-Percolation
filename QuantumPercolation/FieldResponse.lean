import QuantumPercolation.RowCut
import QuantumPercolation.LocalIdentity

/-! Converting the inverse row bound into bounds for the field equation. -/

namespace QuantumPercolation
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K R : Matrix ι ι ℝ} {a w f : ι → ℝ}
  {S : Set ι} {x : ι} {Γ t P C Z V : ℝ}

omit [DecidableEq ι] in
theorem cut_source_center (h : x ∈ S) (h0 : ∀ j ∉ S, K x j = 0) :
    cutSource K S f w x = f x := by
  rw [cutSource,Set.indicator_of_mem h,Pi.add_apply]
  suffices (K *ᵥ Sᶜ.indicator w) x = 0 by rw [this,add_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ S
  · simp [hj]
  simp [h0 j hj]

theorem field_response {g : ι → ℝ}
    (hk : ∀ i, 0 ≤ K x i) (hs : ∑ i, K x i ≤ Γ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (ht : 1 ≤ t) (hp : 0 ≤ P) (hz : 0 ≤ Z) (hc : P * |f x| ≤ C)
    (he : t * V = f x + ((K * diagonal (Real.sqrt ∘ a)) *ᵥ g) x)
    (hresp : ∀ i, K x i ≠ 0 → P * |g i| ≤ Z) :
    P * |V| ≤ C + Γ * Z := by
  have hb : P * |V| ≤ P * |t * V| := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < t)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) ht) hp
  rw [he,← mulVec_mulVec] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left (abs_add_le _ _) hp).trans ?_)
  rw [mul_add]
  refine add_le_add hc (scaled_row hp hz hk hs ?_)
  intro i hi
  rw [mulVec_diagonal,abs_mul,Function.comp_apply,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
    (Real.sqrt_le_one.mpr (ha i).2)) hp).trans (hresp i hi)

omit [Fintype ι] [DecidableEq ι] in
theorem cut_activation_mem {F : Set ι} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    cutActivation S F a i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases hi : i ∈ S ∪ F
  · rw [cutActivation,Set.indicator_of_mem hi]
    exact ha i
  rw [cutActivation,Set.indicator_of_notMem hi]
  exact ⟨le_rfl,zero_le_one⟩

end QuantumPercolation
