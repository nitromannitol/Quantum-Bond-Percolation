import QuantumPercolation.Probability.ConditionalSelection
import QuantumPercolation.FieldKernel

/-! Apply the deterministic transfer and exterior estimates to a
normalized layer field and the fully sampled Schur field. -/

namespace QuantumPercolation

open Matrix Finite
open scoped Matrix

variable {e ι G : Type} [Fintype e] [Fintype ι] [Fintype G]
  [DecidableEq e] [DecidableEq ι]
  {B : Matrix e ι ℝ} {t A Γ δ : ℝ} {E F U M : Finset ι}
  {Q W : ι → Finset ι} {a a' : ι → ℝ}

/-- Forward and reverse comparison of the actual Schur fields at a
normalized active layer. This yields a qualifying offered coordinate
and the earlier- and later-site estimates used for rank. -/
theorem schur_layer_bounds (R : Matrix e G ℝ)
    (hl : FreeSiteBound (gram B) t A Γ δ E F Q W a)
    (hl' : FreeSiteBound (gram B) t A Γ δ E F Q W a')
    (hK : ∀ i j, 0 ≤ gram B i j) (hΓ : 0 < Γ)
    (hrow : ∀ i, ∑ j, gram B i j ≤ Γ)
    (hnear : ∀ x ∈ E, ∀ i ∈ Q x, ∀ j, gram B i j ≠ 0 → j ∈ W x)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (ha' : ∀ i, a' i ∈ Set.Icc (0 : ℝ) 1)
    (hE : ∀ i ∉ F, a i ≠ 0 → i ∈ E) (hE' : ∀ i ∉ F, a' i ≠ 0 → i ∈ E)
    (hd : ∀ i ∉ U, a' i = a i)
    (hunit : IsUnit (background B t a)) (hunit' : IsUnit (background B t a'))
    (hA : 1 ≤ A) (hδ : 0 < δ) (hs : δ ≤ 1/2)
    (hsmall : 2 * δ * A * (1 + 2 * A) ≤ 1 / 2)
    (hU : U ⊆ E) (hM : M ⊆ E) (hself : ∀ i ∈ U, i ∈ W i)
    {g : G → ℝ} {x : ι}
    (hc : chooseLayerField (schurField B t R a).mulVecLin U M hδ = some (g, x)) :
    (∃ i ∈ U ∩ W x, 1 / (4 * A) ≤ |(schurField B t R a' *ᵥ g) i|) ∧
    (∀ i ∈ M, Disjoint U (W i) →
      |(schurField B t R a' *ᵥ g) i| ≤ Real.sqrt δ + 2 * δ * A) ∧
    (∀ i ∈ E, (∀ j ∈ W i, j ∈ E → j ∈ U) →
      (∀ j ∈ Q i, ∀ k, (B.transpose * R) j k = 0) →
      |(schurField B t R a' *ᵥ g) i| ≤ δ * (1 + 2 * A)) := by
  let w := schurField B t R a *ᵥ g
  let u := schurField B t R a' *ᵥ g
  obtain ⟨hx, hn, hw, hm⟩ := chooseLayerField_some_spec _ _ _ _ hc
  change fieldMax U w = 1 at hn
  change |w x| = 1 at hw
  change fieldMax M w < Real.sqrt δ at hm
  have he := (schurField_residual B t R hunit' g).trans (schurField_residual B t R hunit g).symm
  have hA' : 0 ≤ A := by linarith
  have hf := field_transfer hl' hK hΓ hrow hnear ha ha' hE' hd he hA' hδ.le hs
  have hr := field_transfer hl hK hΓ hrow hnear ha' ha hE
    (fun i hi => (hd i hi).symm) he.symm hA' hδ.le hs
  have hglobal : fieldMax U (u - w) ≤ 2 * A * fieldMax U w :=
    (fieldMax_mono (u - w) hU).trans hf.1
  have hu : fieldMax U u ≤ 1 + 2 * A := by
    rw [← hn]
    apply fieldMax_le_add_of_sub (by positivity)
    intro i hi
    exact (le_fieldMax (u - w) hi).trans (by simpa only [hn, mul_one] using hglobal)
  refine ⟨exists_good_offered_site U (W x) w u (Finset.mem_inter.mpr ⟨hx, hself x hx⟩)
    hw hn hA hδ.le hsmall hglobal (hr.2 x (hU hx)), ?_, ?_⟩
  · intro i hi hdisj
    have hdiff := hf.2 i (hM hi)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, hn, mul_one] at hdiff
    simp [fieldMax] at hdiff
    calc
      _ = |w i + (u i - w i)| := by rw [add_sub_cancel]
      _ ≤ |w i| + |u i - w i| := abs_add_le _ _
      _ ≤ _ := add_le_add ((le_fieldMax w hi).trans hm.le) hdiff
  · intro i hi hWi hRi
    have hlocal : |u i| ≤ δ * fieldMax U u := by
      apply exterior_field hl' ha' hδ.le hi (fun j hj hf hn => hWi j hj (hE' j hf hn))
      intro j hj
      rw [schurField_residual B t R hunit' g, Matrix.mulVec, dotProduct]
      simp [hRi j hj]
    exact hlocal.trans (mul_le_mul_of_nonneg_left hu hδ.le)

end QuantumPercolation
