import QuantumPercolation.FieldMax
import Mathlib.Algebra.Module.LinearMap.Defs

/-! Choose a normalized violating field and the offered sites in a
continued radial layer, as in Section 5.2. -/

namespace QuantumPercolation

variable {ι G : Type*}

theorem fieldMax_smul_of_nonneg (s : Finset ι) (v : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    fieldMax s (c • v) = c * fieldMax s v := by
  refine le_antisymm (fieldMax_le (mul_nonneg hc (fieldMax_nonneg _ _)) ?_) ?_
  · intro i hi
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (le_fieldMax v hi) hc
  · by_cases h : 0 < fieldMax s v
    · obtain ⟨i, hi, he⟩ := fieldMax_attained h
      rw [he]
      calc
        _ = |(c • v) i| := by rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
        _ ≤ _ := le_fieldMax _ hi
    · rw [le_antisymm (le_of_not_gt h) (fieldMax_nonneg s v), mul_zero]
      exact fieldMax_nonneg _ _

/-- A failure of the stopping inequality permits a normalized field
whose modulus on the already marked sites is strictly below sqrt(delta).
The maximizing site is chosen inside the still untreated set. -/
theorem exists_normalized_selection_field [AddCommMonoid G] [Module ℝ G]
    (T : G →ₗ[ℝ] (ι → ℝ)) (untreated marked : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hfail : ¬ ∀ g, fieldMax untreated (T g) ≤
      (Real.sqrt δ)⁻¹ * fieldMax marked (T g)) :
    ∃ g x, x ∈ untreated ∧ fieldMax untreated (T g) = 1 ∧
      |T g x| = 1 ∧ fieldMax marked (T g) < Real.sqrt δ := by
  push Not at hfail
  obtain ⟨g, hg⟩ := hfail
  let u := fieldMax untreated (T g)
  have hδ₀ := Real.sqrt_pos.mpr hδ
  have hu : 0 < u := (mul_nonneg (inv_nonneg.mpr hδ₀.le) (fieldMax_nonneg _ _)).trans_lt hg
  have hmark : fieldMax marked (T g) < Real.sqrt δ * u := by
    have h := (mul_lt_mul_of_pos_left hg hδ₀)
    rwa [← mul_assoc, mul_inv_cancel₀ hδ₀.ne', one_mul] at h
  let g' := u⁻¹ • g
  have hnorm : fieldMax untreated (T g') = 1 := by
    rw [show T g' = u⁻¹ • T g from T.map_smul _ _, fieldMax_smul_of_nonneg _ _ (inv_nonneg.mpr hu.le)]
    exact inv_mul_cancel₀ hu.ne'
  have hsmall : fieldMax marked (T g') < Real.sqrt δ := by
    rw [show T g' = u⁻¹ • T g from T.map_smul _ _, fieldMax_smul_of_nonneg _ _ (inv_nonneg.mpr hu.le)]
    have h := mul_lt_mul_of_pos_left hmark (inv_pos.mpr hu)
    rw [mul_left_comm, inv_mul_cancel₀ hu.ne', mul_one] at h
    exact h
  obtain ⟨x, hx, hmax⟩ := fieldMax_attained (show 0 < fieldMax untreated (T g') by rw [hnorm]; norm_num)
  exact ⟨g', x, hx, hnorm, hmax.symm.trans hnorm, hsmall⟩

/-- Stop when the sampling inequality holds; otherwise choose the
normalized violating input and one untreated maximizing site. This
choice only uses the field map and marks from before the current layer. -/
noncomputable def chooseLayerField [AddCommMonoid G] [Module ℝ G]
    (T : G →ₗ[ℝ] (ι → ℝ)) (untreated marked : Finset ι) {δ : ℝ} (hδ : 0 < δ) :
    Option (G × ι) := by
  classical
  exact if h : ∀ g, fieldMax untreated (T g) ≤ (Real.sqrt δ)⁻¹ * fieldMax marked (T g) then
    none
  else
    let h' := exists_normalized_selection_field T untreated marked hδ h
    some (h'.choose, h'.choose_spec.choose)

theorem chooseLayerField_none_iff [AddCommMonoid G] [Module ℝ G]
    (T : G →ₗ[ℝ] (ι → ℝ)) (untreated marked : Finset ι) {δ : ℝ} (hδ : 0 < δ) :
    chooseLayerField T untreated marked hδ = none ↔
      ∀ g, fieldMax untreated (T g) ≤ (Real.sqrt δ)⁻¹ * fieldMax marked (T g) := by
  classical
  by_cases h : ∀ g, fieldMax untreated (T g) ≤ (Real.sqrt δ)⁻¹ * fieldMax marked (T g) <;>
    simp [chooseLayerField, h]

theorem chooseLayerField_some_spec [AddCommMonoid G] [Module ℝ G]
    (T : G →ₗ[ℝ] (ι → ℝ)) (untreated marked : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    {g : G} {x : ι} (hchoice : chooseLayerField T untreated marked hδ = some (g, x)) :
    x ∈ untreated ∧ fieldMax untreated (T g) = 1 ∧ |T g x| = 1 ∧
      fieldMax marked (T g) < Real.sqrt δ := by
  classical
  unfold chooseLayerField at hchoice
  split at hchoice
  · contradiction
  · rename_i h
    let hw := exists_normalized_selection_field T untreated marked hδ h
    have hg : hw.choose = g := congrArg Prod.fst (Option.some.inj hchoice)
    have hx : hw.choose_spec.choose = x := congrArg Prod.snd (Option.some.inj hchoice)
    rw [← hg, ← hx]
    exact hw.choose_spec.choose_spec

/-- If a normalized field contracts by delta beyond the first two h
units, a site attaining modulus one lies inside that initial range. -/
theorem maximizing_site_before {radius : ι → ℕ} {b h : ℕ} {δ : ℝ}
    (hδ : δ < 1) {v : ι → ℝ} {untreated : Finset ι} {x : ι} (hx : x ∈ untreated)
    (hv : |v x| = 1) (hnorm : fieldMax untreated v = 1)
    (hcontract : ∀ y ∈ untreated, b + 2 * h ≤ radius y →
      |v y| ≤ δ * fieldMax untreated v) :
    radius x < b + 2 * h := by
  by_contra! hn
  have hh := hcontract x hx hn
  rw [hv, hnorm, mul_one] at hh
  exact hδ.not_ge hh

/-- The offered neighborhood lies wholly within the current layer's
first four h units when radius is 1-Lipschitz. -/
theorem offered_sites_radial_bound [DecidableEq ι] (radius : ι → ℕ)
    (dist : ι → ι → ℕ) (hlip : ∀ x y, radius y ≤ radius x + dist x y)
    (untreated neighborhood : Finset ι) {b h : ℕ} {x : ι}
    (hU : ∀ y ∈ untreated, b ≤ radius y)
    (hW : ∀ y ∈ neighborhood, dist x y ≤ 2 * h) (hx : radius x < b + 2 * h) :
    ∀ i ∈ untreated ∩ neighborhood, b ≤ radius i ∧ radius i < b + 4 * h := by
  intro i hi
  obtain ⟨hiU, hiW⟩ := Finset.mem_inter.mp hi
  have hdist := hlip x i
  have hnear := hW i hiW
  exact ⟨hU i hiU, by omega⟩

/-- The reverse transfer bound makes some offered coordinate large in
the fully sampled field. The local witness has modulus one before the
pending original bits are revealed. -/
theorem exists_good_offered_site [DecidableEq ι] (untreated neighborhood : Finset ι)
    (w u : ι → ℝ) {x : ι} (hx : x ∈ untreated ∩ neighborhood)
    (hlocal : |w x| = 1) (hmax : fieldMax untreated w = 1)
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hsmall : 2 * δ * A * (1 + 2 * A) ≤ 1 / 2)
    (hglobal : fieldMax untreated (u - w) ≤ 2 * A * fieldMax untreated w)
    (hreverse : |w x - u x| ≤ A * fieldMax (untreated ∩ neighborhood) u +
      2 * δ * A * fieldMax untreated u) :
    ∃ i ∈ untreated ∩ neighborhood, 1 / (4 * A) ≤ |u i| := by
  let D := untreated ∩ neighborhood
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hu : fieldMax untreated u ≤ 1 + 2 * A := by
    rw [hmax] at hglobal
    rw [← hmax]
    apply fieldMax_le_add_of_sub (by positivity)
    intro i hi
    exact (le_fieldMax (u - w) hi).trans (by simpa only [mul_one] using hglobal)
  have hpoint : 1 ≤ fieldMax D u + |w x - u x| := by
    calc
      _ = |u x + (w x - u x)| := by rw [add_sub_cancel, hlocal]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (le_fieldMax u hx) le_rfl)
  have h := hpoint.trans (add_le_add (le_rfl : fieldMax D u ≤ _) hreverse)
  have herror := (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * δ * A by positivity)).trans hsmall
  have hpos : 0 < 1 / (4 * A) := by positivity
  have hD : 1 / (4 * A) ≤ fieldMax D u := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * A)).2
    nlinarith only [hA, fieldMax_nonneg D u, h, herror,
      mul_nonneg (sub_nonneg.mpr hA) (fieldMax_nonneg D u)]
  obtain ⟨i, hi, he⟩ := fieldMax_attained (hpos.trans_le hD)
  exact ⟨i, hi, he ▸ hD⟩

end QuantumPercolation
