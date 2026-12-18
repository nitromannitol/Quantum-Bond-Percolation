import QuantumPercolation.ChildField
import QuantumPercolation.ResponseScale
import QuantumPercolation.RadialGeometry

/-! Weighted local estimates with the actual free neighborhood retained.
These strengthen the field interfaces used in the conditional count argument. -/

namespace QuantumPercolation

open Matrix Finite
open scoped InnerProductSpace

section ParentCut
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {K : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {O A S F : Set ι}
  {a v φ : ι → ℝ} {dist : ι → ι → ℕ} {Γ t b m r H : ℝ}
  {emb : κ ↪ ι} {x : κ}

theorem ParentCut.symmetric_local (h : ParentCut dist K R S F O A a emb x Γ t b m H)
    (hΓ : 1 ≤ Γ) (hr : r ≤ m) (hr₀ : 0 ≤ r) (hp : ∀ i j, φ i - φ j ≤ dist i j)
    (hv : WithLp.toLp 2 v ∈ (commonSpace K O A)ᗮ)
    {W : Finset ι} (hw : ∀ j, emb j ∉ F → emb j ∈ W)
    (he : ∀ i ∈ S, ((t • (1 : Matrix ι ι ℝ) - weightedGram K a) *ᵥ v) i = 0) :
    |weightField r φ v (emb x)| ≤ responseCost (Fintype.card κ) Γ b m r H *
      fieldMax W (weightField r φ ((Real.sqrt ∘ a)*v)) := by
  rw [weightField, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine h.test.symmetric (v := v ∘ emb) (φ := φ ∘ emb) hΓ hr hr₀
    (fieldMax_nonneg _ _) (fun i => hp _ _) ?_ (h.ortho hv (fun _ _ => rfl)) ?_
  · intro i hi j hj hn
    have hf := h.test.free j hj i hi (by
      change K (emb j) (emb i) ≠ 0
      rw [h.symm.apply]
      exact hn)
    simpa only [weightField, abs_mul, abs_of_pos (Real.exp_pos _),
      Pi.mul_apply, Function.comp_apply] using
      le_fieldMax (weightField r φ ((Real.sqrt ∘ a)*v)) (hw j hf)
  · intro i hi
    rw [child_weightedGram emb (h.cover (emb i) hi)]
    exact he _ hi

end ParentCut

variable {d h D N : ℕ} {P : Finset (OddSite d)}
  {F O : Set P} {a : P → ℝ} {b : StarPatterns d} {z m t r : ℝ} {G : Finset P}

theorem GoodChildren.weightedField_bound (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (hd : 0 < d) (ht : t ∈ testWindow h z) (ht₁ : 1 ≤ t)
    (hr : r ≤ m) (hr₀ : 0 ≤ r) {B : Finset P} (hB : (B : Set P) = F)
    (v φ : P → ℝ) (hp : ∀ i j, φ i - φ j ≤ boxDistance P i j)
    (x : P) (hx : x ∉ G)
    (hv : x ∉ F ∨ WithLp.toLp 2 v ∈ (commonSpace (gram (starIncidence P b)) O Fᶜ)ᗮ) :
    |weightField r φ v x| ≤
      forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) *
        (Real.exp (r * φ x) * fieldMax (boxBall x h)
          (fieldResidual (gram (starIncidence P b)) t a v)) +
      responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m r (h/8) *
        fieldMax (boxBall x (2*h) \ B) (weightField r φ (a*v)) := by
  obtain ⟨Q,e,y,R,rfl,hN,hq,hy⟩ := hgood.at_site hs diam ho ha haO haF ht x hx
  have hΓ : 1 ≤ (2*(d:ℝ))^2 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact one_le_pow₀ (by linarith)
  have hQ (i : Q) : oddSetInclusion e i ∈ boxBall (oddSetInclusion e y) h :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq i⟩
  have hW (i : Q) (hi : oddSetInclusion e i ∉ F) :
      oddSetInclusion e i ∈ boxBall (oddSetInclusion e y) (2*h) \ B := by
    rw [← hB] at hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hq i).trans
      (by omega)⟩, hi⟩
  simpa only [hN] using hy.field hΓ ht₁ hr hr₀ hp hv hQ hW

/-- The symmetric row bound retains the local weighted maximum of
the square-root-activated wave on free sites. -/
theorem GoodChildren.weightedSymmetric_bound (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (hd : 0 < d) (ht : t ∈ testWindow h z)
    (hr : r ≤ m) (hr₀ : 0 ≤ r) {B : Finset P} (hB : (B : Set P) = F)
    (v φ : P → ℝ) (hp : ∀ i j, φ i - φ j ≤ boxDistance P i j)
    (x : P) (hx : x ∉ G)
    (hv : WithLp.toLp 2 v ∈ (commonSpace (gram (starIncidence P b)) O Fᶜ)ᗮ)
    (he : ∀ i, boxDistance P x i ≤ 2*h →
      ((t • (1 : Matrix P P ℝ) - oddSquare (starIncidence P b) a) *ᵥ v) i = 0) :
    |weightField r φ v x| ≤ responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m r (h/8) *
      fieldMax (boxBall x (2*h) \ B) (weightField r φ ((Real.sqrt ∘ a)*v)) := by
  obtain ⟨Q,e,y,R,rfl,hN,hq,hy⟩ := hgood.at_site hs diam ho ha haO haF ht x hx
  have hΓ : 1 ≤ (2*(d:ℝ))^2 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact one_le_pow₀ (by linarith)
  have hW (i : Q) (hi : oddSetInclusion e i ∉ F) :
      oddSetInclusion e i ∈ boxBall (oddSetInclusion e y) (2*h) \ B := by
    rw [← hB] at hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hq i).trans
      (by omega)⟩, hi⟩
  rw [← hN]
  refine hy.symmetric_local hΓ hr hr₀ hp hv hW ?_
  intro i hi
  apply he
  have hl := inner_margin (d := boxDistance P) (fun _ _ _ => cellDist_triangle _ _ _)
    diam hs hi (j := i)
    (by rw [show boxDistance P i i = 0 from cellDist_self _]; decide)
  omega

/-- Retain one fixed successful child with the genuine relative margin.
Both weighted estimates use that same child, and the symmetric equation
is only required to vanish on the child itself. -/
theorem GoodChildren.exists_child_local_bounds (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (hd : 0 < d) (ht : t ∈ testWindow h z) (ht₁ : 1 ≤ t)
    (hr : r ≤ m) (hr₀ : 0 ≤ r) {B : Finset P} (hB : (B : Set P) = F)
    (x : P) (hx : x ∉ G) :
    ∃ Q : Finset P, Q.card = N ∧ Q ⊆ boxBall x h ∧
      (∀ i : P, 4*boxDistance P x i < h → i ∈ Q) ∧
      (∀ v φ : P → ℝ, (∀ i j, φ i - φ j ≤ boxDistance P i j) →
        (x ∉ F ∨ WithLp.toLp 2 v ∈ (commonSpace (gram (starIncidence P b)) O Fᶜ)ᗮ) →
        |weightField r φ v x| ≤
        forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) *
          (Real.exp (r * φ x) * fieldMax Q (fieldResidual (gram (starIncidence P b)) t a v)) +
        responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m r (h/8) *
          fieldMax (boxBall x (2*h) \ B) (weightField r φ (a*v))) ∧
      (∀ v φ : P → ℝ, (∀ i j, φ i - φ j ≤ boxDistance P i j) →
        WithLp.toLp 2 v ∈ (commonSpace (gram (starIncidence P b)) O Fᶜ)ᗮ →
        (∀ i ∈ Q, ((t • (1 : Matrix P P ℝ) - oddSquare (starIncidence P b) a) *ᵥ v) i = 0) →
        |weightField r φ v x| ≤ responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m r (h/8) *
          fieldMax (boxBall x (2*h) \ B) (weightField r φ ((Real.sqrt ∘ a)*v))) := by
  obtain ⟨Q,e,hN,hq,hm,htest⟩ := hgood x hx
  have hself : boxDistance P x x = 0 := cellDist_self _
  let y : Q := ⟨x.val,hm x (by omega)⟩
  have hyx : oddSetInclusion e y = x := Subtype.ext rfl
  obtain ⟨R,hy⟩ := star_parent_cut e y hs diam hm ho ha haO haF ht htest
  let Q' : Finset P := Finset.univ.map (oddSetInclusion e)
  have hN' : Fintype.card Q = N := by simpa using hN
  have hmem (i : Q) : oddSetInclusion e i ∈ Q' :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hΓ : 1 ≤ (2*(d:ℝ))^2 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact one_le_pow₀ (by linarith)
  have hW (i : Q) (hi : oddSetInclusion e i ∉ F) :
      oddSetInclusion e i ∈ boxBall x (2*h) \ B := by
    rw [← hB] at hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hq i).trans
      (by omega)⟩, hi⟩
  refine ⟨Q', by simp [Q', hN], ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq j⟩
  · intro i hi
    exact Finset.mem_map.mpr ⟨⟨i.val,hm i hi⟩,Finset.mem_univ _,rfl⟩
  · intro v φ hp hv
    simpa only [hN', hyx] using hy.field hΓ ht₁ hr hr₀ hp hv hmem hW
  · intro v φ hp hv he
    rw [← hN']
    refine hy.symmetric_local hΓ hr hr₀ hp hv hW ?_
    intro i hi
    have hm' := inner_margin (d := boxDistance P) (fun _ _ _ => cellDist_triangle _ _ _)
      diam hs hi (j := i) (by rw [show boxDistance P i i = 0 from cellDist_self _]; decide)
    exact he i (Finset.mem_map.mpr ⟨⟨i.val,hm i hm'⟩,Finset.mem_univ _,rfl⟩)

/-- The unweighted field estimate for either of the two allowed inputs:
the observation site is free, or the field is perpendicular to the old
common space. -/
theorem GoodChildren.field_bound_at (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (hd : 0 < d) (ht : t ∈ testWindow h z) (ht₁ : 1 ≤ t) (hm : 0 ≤ m)
    {B : Finset P} (hB : (B : Set P) = F) {C δ : ℝ}
    (hc : forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) ≤ C / (4*((2*(d:ℝ))^2)))
    (hz : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m 0 (h/8) ≤ δ)
    (v : P → ℝ) (x : P) (hx : x ∉ G)
    (hv : x ∉ F ∨ WithLp.toLp 2 v ∈ (commonSpace (gram (starIncidence P b)) O Fᶜ)ᗮ) :
    |v x| ≤ C / (4*((2*(d:ℝ))^2)) * fieldMax (boxBall x h)
      (fieldResidual (gram (starIncidence P b)) t a v) +
      δ * fieldMax (boxBall x (2*h) \ B) (a*v) := by
  have hw := hgood.weightedField_bound hs diam ho ha haO haF hd ht ht₁ hm le_rfl hB
    v (fun _ => 0) (fun _ _ => by simp) x hx hv
  have hzero (u : P → ℝ) : weightField 0 (fun _ => 0) u = u := by ext; simp [weightField]
  rw [hzero, hzero, zero_mul, Real.exp_zero, one_mul] at hw
  exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right hc (fieldMax_nonneg _ _))
    (mul_le_mul_of_nonneg_right hz (fieldMax_nonneg _ _)))

/-- A zero local residual gives the one-half contraction of the
weighted activated field in the actual free neighborhood. -/
theorem GoodChildren.field_contraction_at (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (hd : 0 < d) (ht : t ∈ testWindow h z) (ht₁ : 1 ≤ t)
    (hr : r ≤ m) (hr₀ : 0 ≤ r) {B : Finset P} (hB : (B : Set P) = F)
    (hc : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m r (h/8) ≤ 1/2)
    (v φ : P → ℝ) (hp : ∀ i j, φ i - φ j ≤ boxDistance P i j)
    (x : P) (hx : x ∉ G)
    (hv : x ∉ F ∨ WithLp.toLp 2 v ∈ (commonSpace (gram (starIncidence P b)) O Fᶜ)ᗮ)
    (he : ∀ i ∈ boxBall x h, fieldResidual (gram (starIncidence P b)) t a v i = 0) :
    |weightField r φ v x| ≤ (1/2) *
      fieldMax (boxBall x (2*h) \ B) (weightField r φ (a*v)) := by
  have hw := hgood.weightedField_bound hs diam ho ha haO haF hd ht ht₁ hr hr₀ hB
    v φ hp x hx hv
  have hz : fieldMax (boxBall x h) (fieldResidual (gram (starIncidence P b)) t a v) = 0 :=
    le_antisymm (fieldMax_le le_rfl fun j hj => by simp [he j hj]) (fieldMax_nonneg _ _)
  rw [hz, mul_zero, mul_zero, zero_add] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right hc (fieldMax_nonneg _ _))

theorem GoodChildren.symmetric_contraction_at (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (hd : 0 < d) (ht : t ∈ testWindow h z)
    (hr : r ≤ m) (hr₀ : 0 ≤ r) {B : Finset P} (hB : (B : Set P) = F)
    (hc : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m r (h/8) ≤ 1/2)
    (v φ : P → ℝ) (hp : ∀ i j, φ i - φ j ≤ boxDistance P i j)
    (x : P) (hx : x ∉ G)
    (hv : WithLp.toLp 2 v ∈ (commonSpace (gram (starIncidence P b)) O Fᶜ)ᗮ)
    (he : ∀ i, boxDistance P x i ≤ 2*h →
      ((t • (1 : Matrix P P ℝ) - oddSquare (starIncidence P b) a) *ᵥ v) i = 0) :
    |weightField r φ v x| ≤ (1/2) *
      fieldMax (boxBall x (2*h) \ B) (weightField r φ ((Real.sqrt ∘ a)*v)) :=
  (hgood.weightedSymmetric_bound hs diam ho ha haO haF hd ht hr hr₀ hB v φ hp x hx hv he).trans
    (mul_le_mul_of_nonneg_right hc (fieldMax_nonneg _ _))

/-- The same maximum argument applies to an activated field since
each activation lies between zero and one. -/
theorem weightedField_max_of_local {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Finset ι) (W : ι → Finset ι) (a v φ : ι → ℝ) (r : ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hl : ∀ x ∉ G, |weightField r φ v x| ≤
      (1/2) * fieldMax (W x) (weightField r φ (a*v))) :
    fieldMax Finset.univ (weightField r φ v) ≤ fieldMax G (weightField r φ v) := by
  have hbound (x : ι) : fieldMax (W x) (weightField r φ (a*v)) ≤
      fieldMax Finset.univ (weightField r φ v) := by
    apply fieldMax_le (fieldMax_nonneg _ _)
    intro i hi
    have h := le_fieldMax (weightField r φ v) (Finset.mem_univ i)
    refine le_trans ?_ h
    rw [weightField, weightField, Pi.mul_apply, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (ha i).1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (ha i).2)
      (Real.exp_pos _).le
  by_contra! hn
  obtain ⟨x,_,hx⟩ := fieldMax_attained ((fieldMax_nonneg _ _).trans_lt hn)
  by_cases hxG : x ∈ G
  · exact hn.not_ge (hx.le.trans (le_fieldMax _ hxG))
  have hb := (hl x hxG).trans (mul_le_mul_of_nonneg_left (hbound x) (by norm_num : (0:ℝ) ≤ 1/2))
  linarith [fieldMax_nonneg G (weightField r φ v)]

theorem GoodChildren.global_field_decay (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (hd : 0 < d) (ht : t ∈ testWindow h z) (ht₁ : 1 ≤ t)
    (hr : r ≤ m) (hr₀ : 0 ≤ r) {B : Finset P} (hB : (B : Set P) = F)
    (hc : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m r (h/8) ≤ 1/2)
    (v φ : P → ℝ) (hp : ∀ i j, φ i - φ j ≤ boxDistance P i j)
    (hg : ∀ i ∈ G, φ i = 0)
    (hv : WithLp.toLp 2 v ∈ (commonSpace (gram (starIncidence P b)) O Fᶜ)ᗮ)
    (he : fieldResidual (gram (starIncidence P b)) t a v = 0) (x : P) :
    |v x| ≤ Real.exp (-r * φ x) * fieldMax G v := by
  have hl (i : P) (hi : i ∉ G) : |weightField r φ v i| ≤
      (1/2) * fieldMax (boxBall i (2*h) \ B) (weightField r φ (a*v)) := by
    exact hgood.field_contraction_at hs diam ho ha haO haF hd ht ht₁ hr hr₀ hB hc
      v φ hp i hi (Or.inr hv) (fun j _ => congrFun he j)
  have hb := (le_fieldMax _ (Finset.mem_univ x)).trans
    (weightedField_max_of_local G (fun i => boxBall i (2*h) \ B) a v φ r ha hl)
  have hm : fieldMax G (weightField r φ v) ≤ fieldMax G v := by
    apply fieldMax_le (fieldMax_nonneg _ _)
    intro i hi
    simpa [weightField,hg i hi] using le_fieldMax v hi
  rw [neg_mul,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  simpa only [weightField,abs_mul,abs_of_pos (Real.exp_pos _)] using hb.trans hm

/-- The source of a restored-column Schur field misses the child of
any sufficiently distant free site. Its exterior estimate holds for
every continuous admissible background. -/
theorem radial_exterior_schur_field {E frozen exceptional restored : Finset P}
    {radius : P → ℕ} {start : ℕ} (hb : 1 ≤ start) (hh : 1 ≤ h)
    (hR : restored ⊆ exceptional) (hr : ∀ i j, radius i ≤ radius j + boxDistance P i j)
    (hg : ∀ i ∈ exceptional, radius i = 0)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hE : ∀ i ∉ frozen, a i ≠ 0 → i ∈ E) {A δ : ℝ} (hδ : 0 ≤ δ)
    (hl : FreeSiteBound (gram (starIncidence P b)) t A ((2*(d:ℝ))^2) δ E frozen
      (fun x => boxBall x h) (fun x => boxBall x (2*h)) a)
    (hunit : IsUnit (background (starIncidence P b) t a))
    (g : restored → ℝ) (x : P) (hx : x ∈ E) (hxrad : start + 2*h ≤ radius x) :
    let B := starIncidence P b
    let R := B.submatrix id (fun i : restored => i.val)
    let w := schurField B t R a *ᵥ g
    |w x| ≤ δ * fieldMax (E.filter fun i => start ≤ radius i) w := by
  intro B R w
  apply exterior_field hl ha hδ hx
  · intro i hi hf hn
    refine Finset.mem_filter.mpr ⟨hE i hf hn, ?_⟩
    have hdist := boxBall_mem.mp hi
    have hrad := hr x i
    omega
  · intro i hi
    have hsource : ∀ j : restored, (B.transpose * R) i j = 0 :=
      radial_source b restored hr (fun j hj => hg j (hR hj)) (i := x) (by omega) hh i hi
    rw [schurField_residual B t R hunit g, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [hsource j, zero_mul]

end QuantumPercolation
