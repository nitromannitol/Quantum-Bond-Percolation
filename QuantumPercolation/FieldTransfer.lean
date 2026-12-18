import QuantumPercolation.FieldResidual

/-! The exterior and transfer estimates from the free-site inequality. -/

namespace QuantumPercolation
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Matrix ι ι ℝ} {t A Γ δ : ℝ} {E F D : Finset ι}
  {Q W : ι → Finset ι} {a a' w u : ι → ℝ}

/-- The free-site part of (4.5), with the actual residual on the entire parent. -/
def FreeSiteBound (K : Matrix ι ι ℝ) (t A Γ δ : ℝ) (E F : Finset ι)
    (Q W : ι → Finset ι) (a : ι → ℝ) : Prop :=
  ∀ x ∈ E, ∀ v : ι → ℝ, |v x| ≤ A / (4 * Γ) * fieldMax (Q x) (fieldResidual K t a v) +
    δ * fieldMax (W x \ F) (a * v)

omit [Fintype ι] in
theorem activated_max_le {R U : Finset ι} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hU : ∀ i ∈ R, i ∉ F → a i ≠ 0 → i ∈ U) (v : ι → ℝ) :
    fieldMax (R \ F) (a * v) ≤ fieldMax U v := by
  apply fieldMax_le (fieldMax_nonneg _ _)
  intro i hi
  obtain ⟨hr,hf⟩ := Finset.mem_sdiff.mp hi
  rw [Pi.mul_apply, abs_mul, abs_of_nonneg (ha i).1]
  by_cases hn : a i = 0
  · simpa [hn] using fieldMax_nonneg U v
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha i).2).trans (le_fieldMax v (hU i hr hf hn))

theorem exterior_field (hl : FreeSiteBound K t A Γ δ E F Q W a)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    {U : Finset ι} {x : ι} (hx : x ∈ E)
    (hU : ∀ i ∈ W x, i ∉ F → a i ≠ 0 → i ∈ U)
    (hf : ∀ i ∈ Q x, fieldResidual K t a w i = 0) :
    |w x| ≤ δ * fieldMax U w := by
  have hz : fieldMax (Q x) (fieldResidual K t a w) = 0 :=
    le_antisymm (fieldMax_le le_rfl fun i hi => by simp [hf i hi]) (fieldMax_nonneg _ _)
  have h := hl x hx w
  rw [hz,mul_zero,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (activated_max_le ha hU w) hδ)

theorem field_transfer (hl : FreeSiteBound K t A Γ δ E F Q W a')
    (hK : ∀ i j, 0 ≤ K i j) (hΓ : 0 < Γ) (hrow : ∀ i, ∑ j, K i j ≤ Γ)
    (hnear : ∀ x ∈ E, ∀ i ∈ Q x, ∀ j, K i j ≠ 0 → j ∈ W x)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (ha' : ∀ i, a' i ∈ Set.Icc (0 : ℝ) 1)
    (hE : ∀ i ∉ F, a' i ≠ 0 → i ∈ E)
    (hd : ∀ i ∉ D, a' i = a i)
    (h : fieldResidual K t a' u = fieldResidual K t a w)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hs : δ ≤ 1/2) :
    fieldMax E (u-w) ≤ 2*A * fieldMax D w ∧
    ∀ x ∈ E, |u x - w x| ≤ A * fieldMax (D ∩ W x) w + 2*δ*A * fieldMax D w := by
  have hpoint (x) (hx : x ∈ E) :
      |u x - w x| ≤ A * fieldMax (D ∩ W x) w + δ * fieldMax E (u-w) := by
    apply (hl x hx (u-w)).trans
    apply add_le_add
    · have hb := fieldResidual_diff_bound K t hK hΓ.le hrow (hnear x hx) ha ha' hd h
      apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A / (4 * Γ))).trans
      rw [← mul_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ hΓ.ne']
      exact mul_le_mul_of_nonneg_right (by linarith) (fieldMax_nonneg _ _)
    · exact mul_le_mul_of_nonneg_left (activated_max_le ha' (fun i _ => hE i) _) hδ
  have hmax : fieldMax E (u-w) ≤ A * fieldMax D w + δ * fieldMax E (u-w) := by
    apply fieldMax_le (add_nonneg (mul_nonneg hA (fieldMax_nonneg _ _))
      (mul_nonneg hδ (fieldMax_nonneg _ _)))
    intro i hi
    exact (hpoint i hi).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (fieldMax_mono w Finset.inter_subset_left) hA) _)
  have hglobal : fieldMax E (u-w) ≤ 2*A * fieldMax D w := by
    linarith [mul_le_mul_of_nonneg_right hs (fieldMax_nonneg E (u-w))]
  refine ⟨hglobal,fun x hx => (hpoint x hx).trans ?_⟩
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left hglobal hδ).trans (le_of_eq (by ring))

end QuantumPercolation
