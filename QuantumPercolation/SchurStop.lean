import QuantumPercolation.FieldKernel
import QuantumPercolation.FieldStop

/-! From the local free-site estimate and stopping decision to the Schur
quadratic form bound, for every allowed completion at the stopping layer. -/

namespace QuantumPercolation
open Matrix
variable {e ι G : Type} [Fintype e] [Fintype ι] [DecidableEq e] [DecidableEq ι] [Fintype G]
  {B : Matrix e ι ℝ} {t A Γ δ : ℝ} {E F U M T : Finset ι}
  {Q W : ι → Finset ι} {a a' : ι → ℝ}

theorem schur_stop (R : Matrix e G ℝ)
    (hl : FreeSiteBound (Finite.gram B) t A Γ δ E F Q W a)
    (hl' : FreeSiteBound (Finite.gram B) t A Γ δ E F Q W a')
    (hK : ∀ i j, 0 ≤ Finite.gram B i j) (hΓ : 0 < Γ)
    (hrow : ∀ i, ∑ j, Finite.gram B i j ≤ Γ)
    (hnear : ∀ x ∈ E, ∀ i ∈ Q x, ∀ j, Finite.gram B i j ≠ 0 → j ∈ W x)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (ha' : ∀ i, a' i ∈ Set.Icc (0 : ℝ) 1)
    (hE : ∀ i ∉ F, a i ≠ 0 → i ∈ E) (hE' : ∀ i ∉ F, a' i ≠ 0 → i ∈ E)
    (hd : ∀ i ∉ U ∪ M, a' i = a i)
    (hunit : IsUnit (background B t a)) (hunit' : IsUnit (background B t a'))
    (hA : 1 ≤ A) (hδ : 0 < δ) (hs : δ ≤ 1/2) (hsmall : 12*A^2*Real.sqrt δ ≤ 1)
    (hD : U ∪ M ⊆ E) (hT : T ⊆ E) (hM : ∀ x ∈ M, Disjoint U (W x))
    (hU : ∀ x ∈ T, ∀ i ∈ W x, i ∈ E → i ∈ U)
    (hR : ∀ x ∈ T, ∀ i ∈ Q x, ∀ j, (B.transpose * R) i j = 0)
    (g : G → ℝ)
    (hstop : fieldMax U (schurField B t R a *ᵥ g) ≤
      (Real.sqrt δ)⁻¹ * fieldMax M (schurField B t R a *ᵥ g)) :
    ∑ i ∈ T, ((schurField B t R a' *ᵥ g) i)^2 ≤
      (144*T.card*A^4*δ) * ∑ i ∈ M, ((schurField B t R a' *ᵥ g) i)^2 := by
  have he := (schurField_residual B t R hunit' g).trans (schurField_residual B t R hunit g).symm
  have hA' : 0 ≤ A := by linarith
  have hf := (field_transfer hl' hK hΓ hrow hnear ha ha' hE' hd he hA' hδ.le hs).1
  have hr := (field_transfer hl hK hΓ hrow hnear ha' ha hE
    (fun i hi => (hd i hi).symm) he.symm hA' hδ.le hs).2
  apply stop_squares hδ.le
  refine stop_tail hA hδ (by linarith) hsmall
    ((le_inv_mul_iff₀ (Real.sqrt_pos.mpr hδ)).mp hstop) ?_ ?_ ?_
  · intro i hi
    exact (le_fieldMax _ (hD hi)).trans hf
  · intro i hi
    refine (hr i (hD (Finset.mem_union_right _ hi))).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (fieldMax_mono _ ?_) hA') _)
    intro j hj
    obtain ⟨hu,hw⟩ := Finset.mem_inter.mp hj
    exact (Finset.mem_union.mp hu).resolve_left fun h => Finset.disjoint_left.mp (hM i hi) h hw
  · intro x hx
    refine exterior_field hl' ha' hδ.le (hT hx) (fun i hi hf hn => hU x hx i hi (hE' i hf hn)) ?_
    intro i hi
    rw [schurField_residual B t R hunit' g, Matrix.mulVec, dotProduct]
    simp [hR x hx i hi]

end QuantumPercolation
