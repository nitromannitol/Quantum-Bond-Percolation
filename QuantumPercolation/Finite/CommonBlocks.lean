import QuantumPercolation.Finite.Common

/-! The component splitting of the common eigenspaces. The block labels
can be distance-two connectivity classes of the frozen sites. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

variable {o c : Type*} [Fintype o] [DecidableEq o] [Fintype c]

private noncomputable def restrictToLabel (label : o → c) (b : c) (v : EuclideanSpace ℝ o) :
    EuclideanSpace ℝ o := by
  classical
  exact WithLp.toLp 2 (fun i => if label i = b then v i else 0)

omit [DecidableEq o] [Fintype c] in
private theorem mulVec_restrictToLabel_eq {K : Matrix o o ℝ}
    {O : Set o} {label : o → c} {v : EuclideanSpace ℝ o}
    (hs : ∀ i ∉ O, v i = 0) (b : c) (i : o)
    (h : ∀ j ∈ O, K i j ≠ 0 → label j = b) :
    (K *ᵥ ⇑(restrictToLabel label b v)) i = (K *ᵥ ⇑v) i := by
  classical
  change (∑ j, K i j * (if label j = b then v j else 0)) = ∑ j, K i j * v j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ O
  · by_cases hk : K i j = 0
    · simp [hk]
    · simp [h j hj hk]
  · simp [hs j hj]

omit [DecidableEq o] [Fintype c] in
private theorem mulVec_restrictToLabel_eq_zero {K : Matrix o o ℝ}
    {O : Set o} {label : o → c} {v : EuclideanSpace ℝ o}
    (hs : ∀ i ∉ O, v i = 0) (b : c) (i : o)
    (h : ∀ j ∈ O, label j = b → K i j = 0) :
    (K *ᵥ ⇑(restrictToLabel label b v)) i = 0 := by
  classical
  change (∑ j, K i j * (if label j = b then v j else 0)) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ O
  · by_cases hb : label j = b
    · simp [h j hj hb]
    · simp [hb]
  · simp [hs j hj]

/-- If occupied rows couple within labels and a free row meets at most
one label, the common eigenspace splits over these labels. -/
theorem commonSummand_eq_iSup_labels (K : Matrix o o ℝ) (O A : Set o) (label : o → c)
    (hblock : ∀ i ∈ O, ∀ j ∈ O, K i j ≠ 0 → label i = label j)
    (hfree : ∀ i ∈ A, ∀ j ∈ O, ∀ k ∈ O, K i j ≠ 0 → K i k ≠ 0 → label j = label k)
    (t : ℝ) :
    commonSummand K O A t =
      ⨆ b, commonSummand K (O ∩ {i | label i = b}) A t := by
  classical
  let U := fun b : c => commonSummand K (O ∩ {i | label i = b}) A t
  apply le_antisymm
  · rintro v ⟨hs, hO, hA⟩
    have hv (b : c) : restrictToLabel label b v ∈ U b := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        by_cases hb : label i = b
        · have hio : i ∉ O := fun h => hi ⟨h, hb⟩
          simp [restrictToLabel, hb, hs i hio]
        · simp [restrictToLabel, hb]
      · rintro i ⟨hi, hb⟩
        change (K *ᵥ ⇑(restrictToLabel label b v)) i = t * (restrictToLabel label b v) i
        rw [mulVec_restrictToLabel_eq hs b i (fun j hj hk => (hblock i hi j hj hk).symm.trans hb)]
        simpa [restrictToLabel, show label i = b from hb] using hO i hi
      · intro i hi
        change (K *ᵥ ⇑(restrictToLabel label b v)) i = 0
        by_cases hmeet : ∃ j ∈ O, label j = b ∧ K i j ≠ 0
        · obtain ⟨j, hj, hb, hK⟩ := hmeet
          rw [mulVec_restrictToLabel_eq hs b i (fun k hk hne => (hfree i hi j hj k hk hK hne).symm.trans hb)]
          exact hA i hi
        · apply mulVec_restrictToLabel_eq_zero hs
          intro j hj hb
          by_contra hK
          exact hmeet ⟨j, hj, hb, hK⟩
    have hsum : ∑ b, restrictToLabel label b v = v := by
      apply WithLp.ofLp_injective
      funext i
      change (WithLp.linearEquiv 2 ℝ (o → ℝ) (∑ b, restrictToLabel label b v)) i = v i
      rw [map_sum]
      simp [restrictToLabel]
    rw [← hsum]
    exact Submodule.sum_mem _ fun b _ => (le_iSup U b) (hv b)
  · apply iSup_le
    rintro b v ⟨hs, hO, hA⟩
    refine ⟨fun i hi => hs i (fun h => hi h.1), ?_, hA⟩
    intro i hi
    by_cases hb : label i = b
    · exact hO i ⟨hi, hb⟩
    · rw [hs i (fun h => hb h.2), mul_zero]
      change (∑ j, K i j * v j) = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ O ∩ {i | label i = b}
      · have hz : K i j = 0 := by
          by_contra hne
          exact hb ((hblock i hi j hj.1 hne).trans hj.2)
        simp [hz]
      · simp [hs j hj]

/-- Taking the span over energies preserves the spatial block splitting. -/
theorem commonSpace_eq_iSup_labels (K : Matrix o o ℝ) (O A : Set o) (label : o → c)
    (hblock : ∀ i ∈ O, ∀ j ∈ O, K i j ≠ 0 → label i = label j)
    (hfree : ∀ i ∈ A, ∀ j ∈ O, ∀ k ∈ O, K i j ≠ 0 → K i k ≠ 0 → label j = label k) :
    commonSpace K O A =
      ⨆ b, commonSpace K (O ∩ {i | label i = b}) A := by
  unfold commonSpace
  calc
    _ = ⨆ t : ℝ, ⨆ b, commonSummand K (O ∩ {i | label i = b}) A t :=
      iSup_congr fun t => commonSummand_eq_iSup_labels K O A label hblock hfree t
    _ = _ := iSup_comm

/-- Every element of the common space is supported on occupied frozen sites. -/
theorem commonSpace_apply_eq_zero {K : Matrix o o ℝ} {O A : Set o} {v : EuclideanSpace ℝ o}
    (hv : v ∈ commonSpace K O A) {i : o} (hi : i ∉ O) : v i = 0 := by
  let C : EuclideanSpace ℝ o →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : o => ℝ) i
  have h : commonSpace K O A ≤ C.ker := by
    apply iSup_le
    rintro t u ⟨hs, _, _⟩
    exact hs i hi
  exact h hv

/-- Common subspaces supported on disjoint occupied sets are orthogonal. -/
theorem commonSpace_isOrtho {K : Matrix o o ℝ} {O O' A A' : Set o}
    (h : Disjoint O O') :
    commonSpace K O A ⟂ commonSpace K O' A' := by
  intro v hv w hw
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ O
  · rw [show w i = 0 from commonSpace_apply_eq_zero hw (fun h' => Set.disjoint_left.mp h hi h'),
      mul_zero]
  · rw [show v i = 0 from commonSpace_apply_eq_zero hv hi, zero_mul]

section Extension

variable {p : Type*} [Fintype p] [DecidableEq p]

omit [DecidableEq o] [DecidableEq p] in
theorem mulVec_extend_zero (K : Matrix p p ℝ) (emb : o ↪ p) (v : o → ℝ) (x : p) :
    (K *ᵥ Function.extend emb v 0) x = ∑ j, K x (emb j) * v j := by
  classical
  change (∑ y, K x y * Function.extend emb v 0 y) = _
  calc
    _ = ∑ y ∈ Finset.univ.map emb, K x y * Function.extend emb v 0 y := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      have hn : ¬ ∃ j, emb j = y := by
        rintro ⟨j, hj⟩
        exact hy (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
      simp [Function.extend_apply' _ _ _ hn]
    _ = _ := by simp [Finset.sum_map, emb.injective.extend_apply]

/-- A summand extends by zero to a larger box if its occupied support
has no couplings to the extra rows. Occupied and free statuses agree on
the embedded box. -/
theorem extend_zero_mem_commonSummand (K : Matrix p p ℝ) (emb : o ↪ p)
    {O A : Set o} {O' A' : Set p} {t : ℝ}
    (hO : ∀ i, emb i ∈ O' ↔ i ∈ O) (hA : ∀ i, emb i ∈ A' ↔ i ∈ A)
    (hfar : ∀ x ∉ Set.range emb, ∀ i ∈ O, K x (emb i) = 0)
    {v : EuclideanSpace ℝ o} (hv : v ∈ commonSummand (K.submatrix emb emb) O A t) :
    WithLp.toLp 2 (Function.extend emb (⇑v) 0) ∈ commonSummand K O' A' t := by
  let w := Function.extend emb (⇑v) 0
  obtain ⟨hs, hOcc, hFree⟩ := hv
  have hw (i : o) : w (emb i) = v i := emb.injective.extend_apply _ _ _
  have hzero (x : p) (hx : x ∉ Set.range emb) : w x = 0 :=
    Function.extend_apply' _ _ _ hx
  have hzeroMul (x : p) (hx : x ∉ Set.range emb) : (K *ᵥ w) x = 0 := by
    rw [mulVec_extend_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ O
    · simp [hfar x hx i hi]
    · simp [hs i hi]
  have hmul (i : o) : (K *ᵥ w) (emb i) = ((K.submatrix emb emb) *ᵥ (⇑v)) i :=
    mulVec_extend_zero K emb (⇑v) (emb i)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change w x = 0
    by_cases he : x ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := he
      rw [hw, hs i (fun hi => hx ((hO i).mpr hi))]
    · exact hzero x he
  · intro x hx
    change (K *ᵥ w) x = t * w x
    by_cases he : x ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := he
      rw [hmul, hw]
      exact hOcc i ((hO i).mp hx)
    · rw [hzeroMul x he, hzero x he, mul_zero]
  · intro x hx
    change (K *ᵥ w) x = 0
    by_cases he : x ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := he
      rw [hmul]
      exact hFree i ((hA i).mp hx)
    · exact hzeroMul x he

end Extension

end QuantumPercolation.Finite
