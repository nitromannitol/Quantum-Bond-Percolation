import QuantumPercolation.ChildRestriction
import QuantumPercolation.Contraction
import QuantumPercolation.FieldTransfer

/-! Pulling the local estimate back to the full parent. -/

namespace QuantumPercolation
open Matrix Finite
open scoped InnerProductSpace
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {K : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {O A S F : Set ι} {a v φ : ι → ℝ}
  {d : ι → ι → ℕ} {Γ t b m r H : ℝ} {emb : κ ↪ ι} {x : κ}

structure ParentCut (d : ι → ι → ℕ) (K : Matrix ι ι ℝ) (R : Matrix κ κ ℝ)
    (S F O A : Set ι) (a : ι → ℝ) (emb : κ ↪ ι) (x : κ) (Γ t b m H : ℝ) : Prop where
  test : TestedCut (fun i j => d (emb i) (emb j)) (K.submatrix emb emb) R
    (emb ⁻¹' S) (emb ⁻¹' F) (emb ⁻¹' O) (emb ⁻¹' A) (a ∘ emb) x Γ t b m H
  block : ∀ i ∈ O, ∀ j ∈ O, K i j ≠ 0 → (i ∈ S ↔ j ∈ S)
  cancel : ∀ i ∈ A, ∀ j ∈ O, ∀ k ∈ O, K i j ≠ 0 → K i k ≠ 0 → (j ∈ S ↔ k ∈ S)
  cover : ∀ i ∈ S, ∀ j, K i j ≠ 0 → j ∈ Set.range emb
  symm : K.IsSymm
  openSites : ∀ i ∈ O, a i = 1

theorem ParentCut.ortho (h : ParentCut d K R S F O A a emb x Γ t b m H)
    (hv : WithLp.toLp 2 v ∈ (commonSpace K O A)ᗮ)
    {w : κ → ℝ} (hw : ∀ i, emb i ∈ O → w i = v (emb i)) :
    WithLp.toLp 2 ((emb ⁻¹' S).indicator w) ∈
      (commonSpace (K.submatrix emb emb) (emb ⁻¹' O) (emb ⁻¹' A))ᗮ := by
  refine cut_orthogonal emb h.block h.cancel ?_ hv ?_
  · intro i hi j hj
    by_contra hn
    exact hi (h.cover j hj.2 i (by rw [h.symm.apply]; exact hn))
  · intro i hi
    by_cases hs : emb i ∈ S <;> simp [hs,hw i hi]

theorem ParentCut.symmetric (h : ParentCut d K R S F O A a emb x Γ t b m H)
    (hΓ : 1 ≤ Γ) (hr : r ≤ m) (hr₀ : 0 ≤ r)
    (hp : ∀ i j, φ i - φ j ≤ d i j)
    (hv : WithLp.toLp 2 v ∈ (commonSpace K O A)ᗮ)
    (he : ∀ i ∈ S, ((t • (1 : Matrix ι ι ℝ) - weightedGram K a) *ᵥ v) i = 0) :
    |weightField r φ v (emb x)| ≤ responseCost (Fintype.card κ) Γ b m r H *
      fieldMax Finset.univ (weightField r φ v) := by
  rw [weightField,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine h.test.symmetric (v := v ∘ emb) (φ := φ ∘ emb) hΓ hr hr₀ (fieldMax_nonneg _ _)
    (fun i => hp _ _) ?_ (h.ortho hv (fun _ _ => rfl)) ?_
  · intro i hi j hj hn
    refine le_trans ?_ (le_fieldMax _ (Finset.mem_univ (emb j)))
    rw [weightField,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (Real.sqrt_le_one.mpr (h.test.act j).2)) (Real.exp_pos _).le
  · intro i hi
    rw [child_weightedGram emb (h.cover (emb i) hi)]
    exact he _ hi

theorem ParentCut.field (h : ParentCut d K R S F O A a emb x Γ t b m H)
    (hΓ : 1 ≤ Γ) (ht : 1 ≤ t) (hr : r ≤ m) (hr₀ : 0 ≤ r)
    (hp : ∀ i j, φ i - φ j ≤ d i j)
    (hv : emb x ∈ A ∨ WithLp.toLp 2 v ∈ (commonSpace K O A)ᗮ)
    {Q W : Finset ι} (hq : ∀ i, emb i ∈ Q) (hw : ∀ i, emb i ∉ F → emb i ∈ W) :
    |weightField r φ v (emb x)| ≤
      forcingCost (Fintype.card κ) Γ b * (Real.exp (r * φ (emb x)) *
        fieldMax Q (fieldResidual K t a v)) +
      responseCost (Fintype.card κ) Γ b m r H * fieldMax W (weightField r φ (a*v)) := by
  have hn := fieldMax_nonneg Q (fieldResidual K t a v)
  rw [weightField,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine h.test.field (v := v ∘ emb) (φ := φ ∘ emb) (f := fieldResidual K t a v ∘ emb)
    hΓ ht hr hr₀ (fieldMax_nonneg _ _) (by positivity) (fun i => hp _ _) ?_ ?_ ?_ ?_
  · exact fun i _ => mul_le_mul_of_nonneg_left (le_fieldMax _ (hq i)) (Real.exp_pos _).le
  · intro i hi j hj hne
    have hm := hw j (h.test.free j hj i hi (by
      change K (emb j) (emb i) ≠ 0
      rw [h.symm.apply]
      exact hne))
    simpa only [weightField,abs_mul,abs_of_pos (Real.exp_pos _),Pi.mul_apply,
      Function.comp_apply] using le_fieldMax (weightField r φ (a*v)) hm
  · rcases hv with hA|hu
    · exact Or.inl hA
    · exact Or.inr (h.ortho hu (fun i hi => by simp [h.openSites _ hi]))
  · intro i hi
    have hk := child_mulVec emb (h.cover (emb i) hi) (a*v)
    change t * v (emb i) = fieldResidual K t a v (emb i) +
      (K.submatrix emb emb *ᵥ ((a*v) ∘ emb)) i
    rw [hk,fieldResidual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_add_cancel]

end
end QuantumPercolation
