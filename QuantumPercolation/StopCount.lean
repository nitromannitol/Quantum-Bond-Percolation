import QuantumPercolation.ActivationPath

/-! Order of the two extreme completion counts after a successful stop. -/

namespace QuantumPercolation
open Matrix Finite
variable {e ι G : Type} [Fintype e] [Fintype ι] [DecidableEq e] [DecidableEq ι] [Fintype G]
  {B : Matrix e ι ℝ} {t A Γ δ : ℝ} {E F U M T : Finset ι}
  {Q W : ι → Finset ι} {a a' : ι → ℝ}


theorem stop_count [DecidableEq G] (R : Matrix e G ℝ)
    (hl : ∀ b : ι → ℝ, (∀ i, b i ∈ Set.Icc (0 : ℝ) 1) → (∀ i ∉ E, b i = a i) →
      FreeSiteBound (gram B) t A Γ δ E F Q W b)
    (hK : ∀ i j, 0 ≤ Finite.gram B i j) (hΓ : 0 < Γ)
    (hrow : ∀ i, ∑ j, Finite.gram B i j ≤ Γ)
    (hnear : ∀ x ∈ E, ∀ i ∈ Q x, ∀ j, Finite.gram B i j ≠ 0 → j ∈ W x)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (ha' : ∀ i, a' i ∈ Set.Icc (0 : ℝ) 1)
    (hE : ∀ i ∉ F, a i ≠ 0 → i ∈ E)
    (hd : ∀ i ∉ U ∪ M, a' i = a i)

    (hunit : IsUnit (background B t a))
    (hmark : ∀ i ∈ M, a' i = 0) (htail : ∀ i ∈ T, a' i = 1) (htu : T ⊆ U)
    (hη : 144*T.card*A^4*δ < 1)
    (hA : 1 ≤ A) (hδ : 0 < δ) (hs : δ ≤ 1/2) (hsmall : 12*A^2*Real.sqrt δ ≤ 1)
    (hD : U ∪ M ⊆ E) (hM : ∀ x ∈ M, Disjoint U (W x))
    (hU : ∀ x ∈ T, ∀ i ∈ W x, i ∈ E → i ∈ U)
    (hR : ∀ x ∈ T, ∀ i ∈ Q x, ∀ j, (B.transpose * R) i j = 0)

    (hstop : ∀ g : G → ℝ, fieldMax U (schurField B t R a *ᵥ g) ≤
      (Real.sqrt δ)⁻¹ * fieldMax M (schurField B t R a *ᵥ g)) :
    strictCountAbove (evenSquare B a' + R * R.transpose) t ≤
      strictCountAbove (evenSquare B (activationPath a' M T 1) + R * R.transpose) t := by
  let b := activationPath a' M T
  have hdiff (s : ℝ) (i) (hi : i ∉ U ∪ M) : b s i = a i := by
    rw [show b s i = a' i from activationPath_outside s
      (fun h => hi (Finset.mem_union_right _ h)) (fun h => hi (Finset.mem_union_left _ (htu h)))]
    exact hd i hi
  have hag (s : ℝ) (i) (hi : i ∉ E) : b s i = a i := hdiff s i fun h => hi (hD h)
  have hfree (s : ℝ) (i) (hi : i ∉ F) (hn : b s i ≠ 0) : i ∈ E := by
    by_contra ne
    rw [hag s i ne] at hn
    exact ne (hE i hi hn)
  have hb (s : ℝ) (hp : s ∈ Set.Icc (0:ℝ) 1) := activationPath_mem ha' hmark htail hp
  have hu (s : ℝ) (hp : s ∈ Set.Icc (0:ℝ) 1) : IsUnit (background B t (b s)) :=
    background_unit (hl _ (hb s hp) (hag s)) (hb s hp) (hfree s)
      hδ.le (by linarith) (hag s) hunit
  have he (s : ℝ) : t • (1 : Matrix e e ℝ) - evenSquare B a' -
      s • evenSquare B (signedActivation M T) = background B t (b s) := by
    unfold b
    rw [background,evenSquare_path,sub_add_eq_sub_sub]
  rw [evenSquare_path,one_smul]
  apply strictCountAbove_restore_signed_mono _ _ _ _ _ _ hη
  · intro s hp
    rw [he]
    exact hu s hp
  · intro s _
    rw [he]
    exact background_isHermitian _ _ _
  · intro s hp g
    rw [he]
    have bound := schur_stop R (hl _ ha (fun _ _ => rfl)) (hl _ (hb s hp) (hag s))
      hK hΓ hrow hnear ha (hb s hp) hE (hfree s) (hdiff s) hunit (hu s hp) hA hδ hs hsmall
      hD (htu.trans (Finset.subset_union_left.trans hD)) hM hU hR g (hstop g)
    simpa only [schurField,← Matrix.mulVec_mulVec] using bound

end QuantumPercolation
