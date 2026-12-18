import QuantumPercolation.Operator

/-! A uniform summable squared pointwise bound makes restriction to a
finite set injective. -/

namespace QuantumPercolation
open scoped ENNReal

theorem finiteDimensional_of_tail {ι : Type} (V : Submodule ℂ (Waves ι))
    (K : Finset ι) {g : ι → ℝ} (hg : Summable g)
    (h : ∀ i ∉ K, ∀ u ∈ V, ‖u i‖ ^ 2 ≤ g i * ‖u‖ ^ 2) :
    FiniteDimensional ℂ V := by
  classical
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hg (1/4) (by norm_num)
  let r : V →ₗ[ℂ] (↥(s ∪ K) → ℂ) :=
    { toFun := fun u i => u.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective r
  apply (injective_iff_map_eq_zero r).mpr
  intro u hu
  have hz (i : ι) (hi : i ∈ s ∪ K) : u.val i = 0 := congrFun hu ⟨i,hi⟩
  have hb : ‖u.val‖ ≤ ‖u.val‖ / 2 := by
    apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
    intro t
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num]
    simp only [Real.rpow_natCast]
    let a := t \ (s ∪ K)
    have ha : Disjoint a s := Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hj)
    calc
      _ = ∑ i ∈ a, ‖u.val i‖^2 := by
        symm
        apply Finset.sum_subset Finset.sdiff_subset
        intro i hi hn
        have hm : i ∈ s ∪ K := by_contra fun he => hn (Finset.mem_sdiff.mpr ⟨hi,he⟩)
        simp [hz i hm]
      _ ≤ ∑ i ∈ a, g i * ‖u.val‖ ^ 2 := Finset.sum_le_sum fun i hi =>
        h i (fun hk => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hk)) _ u.property
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have hl := (le_trans (le_abs_self _) (hs a ha).le)
        exact (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖u.val‖)).trans (le_of_eq (by ring))
  exact Subtype.ext (norm_le_zero_iff.mp (by linarith : ‖u.val‖ ≤ 0))

end QuantumPercolation
