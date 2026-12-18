import QuantumPercolation.Probability.CountingRadialOffer

/-! The actual Section 5 one-strip count contraction. -/

namespace QuantumPercolation
open Matrix Finite FiniteLaw
open scoped Matrix

variable {d h D N b : ℕ} {P : Finset (OddSite d)} {E F G J : Finset P}
  {r : P → ℕ} {shape : StarPatterns d} {O : Set P} {z m t C δ : ℝ}

theorem expect_radial_strip_width_le
    (hgood : GoodChildren P shape F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) (F : Set P) i =
      frozenLabel (boxDistance P) (F : Set P) j → boxDistance P i j ≤ D)
    (ho : O ⊆ (F : Set P)) (hd : 0 < d) (ht : t ∈ testWindow h z)
    (ht₁ : 1 ≤ t) (htrans : Transcendental ℚ t) (hm : 0 ≤ m)
    (hc : forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) ≤ C / (4*((2*(d:ℝ))^2)))
    (hz : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m 0 (h/8) ≤ δ)
    (hC : 1 ≤ C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2)
    (hsmall : 2 * δ * C * (1 + 2 * C) ≤ 1 / 2)
    (hsmall' : 12*C^2*Real.sqrt δ ≤ 1)
    (hη : 144*(Fintype.card P : ℝ)*C^4*δ < 1)
    (hE : ∀ i ∈ E, i ∉ G ∧ i ∉ F) (hJ : J ⊆ G)
    (hr : ∀ i j, r i ≤ r j + boxDistance P i j) (hg : ∀ y ∈ G, r y = 0)
    (hb : 1 ≤ b) (hh : 1 ≤ h)
    (ρ k : ℕ) (hρ : 2 ≤ ρ) (hk : k ≤ ρ ^ 16) (hG : J.card ≤ k)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (hgap : k * (Real.sqrt δ + 2 * δ * C) < 1 / (4 * C))
    (hwidth : 10*h*ρ^43 ≤ ρ^44) (hball : ∀ x : P, (boxBall x (2*h)).card ≤ ρ)
    (old : Finset P) (hold : ∀ i, i ∈ old ↔ i ∉ E ∨ r i < b)
    (sample : P → Bool) (hsample : ∀ i ∉ E, bitActivation (sample i) = binaryActivation O i)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hqρ : 1 + 2 * Real.sqrt ((q * (1 - q))⁻¹) ≤ (ρ : ℝ)) :
    let B := starIncidence P shape
    let R := B.submatrix id (fun i : J => i.val)
    let count := restoredBitCount B R t
    let strip := radialStrip E r b (ρ^44)
    (stripTransition strip sample hq₀.le hq₁.le).expect
      (fun after => (completionWidth count (old ∪ strip) after : ℝ)) ≤
      (completionWidth count old sample : ℝ) * ((ρ : ℝ)^3)⁻¹ := by
  classical
  intro B R count strip
  have hdisj : Disjoint old strip := Finset.disjoint_left.mpr fun i hi hs =>
    ((hold i).mp hi).elim (fun h => h (mem_radialStrip.mp hs).1)
      (fun h => h.not_ge (mem_radialStrip.mp hs).2.1)
  obtain ⟨order, offer, bad, hcap', hbad, hstops⟩ := exists_radial_strip_offer_stop
    hgood hs diam ho hd ht ht₁ htrans hm hc hz hC hδ hδ₁ hsmall hE hJ hr hg hb hh
    ρ k hρ hk hG hlarge hgap hwidth hball old hold sample hsample hq₀ hq₁
  apply expect_completionWidth_stripTransition_le count (restoredBitCount_mono B R t)
    old strip hdisj sample hq₀ hq₁ ρ (by omega) hqρ order offer hcap' bad _ hbad
  intro raw hstop
  obtain ⟨j, hj, marks, hEq, hM, hMdisj, hchoice⟩ := hstops raw hstop
  let n := strip.card
  let originals := fun i : Fin n => (wordEquivFin (Bool × Bool) n raw i).1
  let aFull := originalStripActivation old strip sample order originals
  have ha : ∀ i, aFull i ∈ Set.Icc (0 : ℝ) 1 := wordActivation_mem_Icc _ _ _ _ _ _
  have hag : ∀ i ∉ E, aFull i = binaryActivation O i := by
    intro i hi
    have hiOld := (hold i).mpr (Or.inl hi)
    change wordActivation old strip sample order ((wordEquivFin Bool n).symm originals) false i = _
    simpa only [wordActivation, if_pos hiOld] using hsample i hi
  let U := radialU E r b h j
  let T := Finset.univ \ (old ∪ strip)
  let a := layerActivation aFull U
  let a' := wordActivation old strip sample order (forcedWord offer false n raw) true
  have hU : U ⊆ E := Finset.filter_subset _ _
  have hbg := layer_background ho hU hag
  have ha' := layerActivation_mem ha U
  have hctrl := hgood.background_control hs diam ho hd ht ht₁ htrans hm hc hz hδ.le
    (by linarith) hE ha' hbg.1
  have hT_rad (i : P) (hi : i ∈ T) : i ∈ E ∧ b + ρ^44 ≤ r i := by
    have hn := (Finset.mem_sdiff.mp hi).2
    have ho : i ∉ old := fun h => hn (Finset.mem_union_left _ h)
    have hs : i ∉ strip := fun h => hn (Finset.mem_union_right _ h)
    have he : i ∈ E := by by_contra he; exact ho ((hold i).mpr (Or.inl he))
    have hbr : b ≤ r i := by by_contra! hh; exact ho ((hold i).mpr (Or.inr hh))
    refine ⟨he, ?_⟩
    by_contra! hh
    exact hs (mem_radialStrip.mpr ⟨he, hbr, hh⟩)
  have hsep : layerStart b h j + 2*h ≤ b + ρ^44 := by
    have hmul := Nat.mul_le_mul_left (10*h) (Nat.succ_le_iff.mpr hj)
    rw [Nat.mul_succ] at hmul
    unfold layerStart
    omega
  have hT : T ⊆ U := fun i hi => Finset.mem_filter.mpr ⟨(hT_rad i hi).1, by
    have := (hT_rad i hi).2
    omega⟩
  have hdiff : ∀ i ∉ U ∪ marks, a' i = a i := by
    intro i hi
    have hiU : i ∉ U := fun hu => hi (Finset.mem_union_left _ hu)
    have hiM : i ∉ marks := fun hm => hi (Finset.mem_union_right _ hm)
    have hiOldStrip : i ∈ old ∪ strip := by
      by_contra hh
      exact hiU (hT (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩))
    change a' i = layerActivation aFull U i
    rw [← layerActivation_off aFull U i hiU]
    exact forcedLower_agrees_original old strip sample order offer raw hiOldStrip
      (by rwa [← hEq])
  have hlocal (u : P → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
      (hagree : ∀ i ∉ E, u i = a i) :
      FreeSiteBound (gram B) t C ((2*(d:ℝ))^2) δ E F
        (fun x => boxBall x h) (fun x => boxBall x (2*h)) u :=
    (hgood.background_control hs diam ho hd ht ht₁ htrans hm hc hz hδ.le (by linarith) hE hu
      (fun i hi => (hagree i hi).trans (hbg.1 i hi))).1
  have hη' : 144 * T.card * C^4 * δ < 1 := by
    have hcard : (T.card : ℝ) ≤ Fintype.card P := by exact_mod_cast Finset.card_le_univ T
    exact lt_of_le_of_lt (by gcongr) hη
  exact countAfterStrip_order_at_stop R old strip hdisj sample order offer raw hEq rfl rfl hlocal
    (gram_nonneg B (starIncidence_nonneg P shape)) (by positivity)
    (starGram_row_sum_le P shape) (fun x _ i hi y hy => box_near shape hh hi y hy)
    ha' hbg.2 hdiff hctrl.2.1 hT hη' hC hδ hδ₁ hsmall'
    (Finset.union_subset hU hM) hMdisj
    (fun i hi => radial_later hr (hsep.trans (hT_rad i hi).2))
    (fun i hi => radial_source shape J hr (fun y hy => hg y (hJ hy))
      (by
        have ht' := (hT_rad i hi).2
        have hb' : b ≤ layerStart b h j := by unfold layerStart; omega
        omega) hh) hchoice

end QuantumPercolation
