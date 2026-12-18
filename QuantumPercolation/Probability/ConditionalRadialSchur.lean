import QuantumPercolation.Probability.ConditionalSchurRun
import QuantumPercolation.BackgroundControl

/-! The fixed-original bound of Section 5.2 for the actual cell boxes and radial
backgrounds. -/

namespace QuantumPercolation

open Matrix Finite FiniteLaw
open scoped Matrix

variable {d h D N b : ℕ} {P : Finset (OddSite d)} {E F G J : Finset P}
  {r : P → ℕ} {shape : StarPatterns d} {O : Set P} {z m t C δ : ℝ}

/-- The Schur mark process for the actual successive radial layers. -/
noncomputable def radialSchurRule (P : Finset (OddSite d)) (shape : StarPatterns d)
    (t : ℝ) (J E : Finset P) (r : P → ℕ) (b h : ℕ) (aFull : P → ℝ)
    {δ : ℝ} (hδ : 0 < δ) : MarkLayers P (J → ℝ) :=
  let B := starIncidence P shape
  let R := B.submatrix id (fun i : J => i.val)
  schurMarkLayers B t R (fun j => layerActivation aFull (radialU E r b h j))
    (radialU E r b h) (fun x => boxBall x (2*h)) hδ

theorem radialSchurRule_untreated (aFull : P → ℝ) (hδ : 0 < δ) :
    (radialSchurRule P shape t J E r b h aFull hδ).untreated = radialU E r b h := rfl

theorem radialSchurRule_neighborhood (aFull : P → ℝ) (hδ : 0 < δ) :
    (radialSchurRule P shape t J E r b h aFull hδ).neighborhood =
      fun x => boxBall x (2*h) := rfl

theorem radialSchurRule_delta (aFull : P → ℝ) (hδ : 0 < δ) :
    (radialSchurRule P shape t J E r b h aFull hδ).δ = δ := rfl

/-- Every offered site of a normalized radial Schur layer lies in
its first four h units. -/
theorem radialSchurRule_offer_radius
    (hgood : GoodChildren P shape F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) (F : Set P) i =
      frozenLabel (boxDistance P) (F : Set P) j → boxDistance P i j ≤ D)
    (ho : O ⊆ (F : Set P)) (hd : 0 < d) (ht : t ∈ testWindow h z)
    (ht₁ : 1 ≤ t) (htrans : Transcendental ℚ t) (hm : 0 ≤ m)
    (hc : forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) ≤ C / (4*((2*(d:ℝ))^2)))
    (hz : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m 0 (h/8) ≤ δ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2)
    (hE : ∀ i ∈ E, i ∉ G ∧ i ∉ F) (hJ : J ⊆ G)
    (hr : ∀ i j, r i ≤ r j + boxDistance P i j) (hg : ∀ y ∈ G, r y = 0)
    (hb : 1 ≤ b) (hh : 1 ≤ h)
    (aFull : P → ℝ) (ha : ∀ i, aFull i ∈ Set.Icc (0 : ℝ) 1)
    (hag : ∀ i ∉ E, aFull i = binaryActivation O i)
    (j : ℕ) (marks : Finset P) (g : J → ℝ) (x : P)
    (hchoice : chooseLayerField ((radialSchurRule P shape t J E r b h aFull hδ).field j marks)
      (radialU E r b h j) marks hδ = some (g, x)) :
    ∀ i ∈ (radialSchurRule P shape t J E r b h aFull hδ).offerSites j x, i ∈ E ∧
      layerStart b h j ≤ r i ∧ r i < layerStart b h j + 4*h := by
  let U := radialU E r b h j
  let a := layerActivation aFull U
  let B := starIncidence P shape
  let R := B.submatrix id (fun i : J => i.val)
  have hU : U ⊆ E := Finset.filter_subset _ _
  have hbg := layer_background ho hU hag
  have ha' := layerActivation_mem ha U
  have hctrl := hgood.background_control hs diam ho hd ht ht₁ htrans hm hc hz
    hδ.le (by linarith) hE ha' hbg.1
  change chooseLayerField (schurField B t R a).mulVecLin U marks hδ = some (g, x) at hchoice
  obtain ⟨hx, hn, hw, _⟩ := chooseLayerField_some_spec _ _ _ _ hchoice
  have hxrad : r x < layerStart b h j + 2*h := by
    apply maximizing_site_before (by linarith : δ < 1) hx hw hn
    intro i hi hrad
    have hb' : b ≤ layerStart b h j := by
      unfold layerStart
      omega
    have hz' := radial_source shape J hr (fun y hy => hg y (hJ hy))
      (i := i) (by omega) hh
    apply exterior_field hctrl.1 ha' hδ.le (hU hi)
      (fun y hy hf hn => radial_later hr hrad y hy (hbg.2 y hf hn))
    intro y hy
    change fieldResidual (gram B) t a (schurField B t R a *ᵥ g) y = 0
    rw [schurField_residual B t R hctrl.2.1 g, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero (fun k _ => by
      have hz'' : (B.transpose * R) y k = 0 := hz' y hy k
      rw [hz'', zero_mul])
  intro i hi
  have hiU : i ∈ U := (Finset.mem_inter.mp hi).1
  have hiW : i ∈ boxBall x (2*h) := (Finset.mem_inter.mp hi).2
  have hdist := boxBall_mem.mp hiW
  have hrad := hr i x
  rw [show boxDistance P i x = boxDistance P x i from cellDist_comm _ _] at hrad
  exact ⟨hU hiU, (Finset.mem_filter.mp hiU).2, by omega⟩

/-- Condition on the exact original background completions. The
qualifying-site estimate and rank cap hold on the actual parent
matrix, with the lead's concrete cut and geometry lemmas. -/
theorem prob_radialSchurRule_nonstop_le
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
    (hE : ∀ i ∈ E, i ∉ G ∧ i ∉ F) (hJ : J ⊆ G)
    (hr : ∀ i j, r i ≤ r j + boxDistance P i j) (hg : ∀ y ∈ G, r y = 0)
    (hb : 1 ≤ b) (hh : 1 ≤ h)
    (aFull : P → ℝ) (ha : ∀ i, aFull i ∈ Set.Icc (0 : ℝ) 1)
    (hag : ∀ i ∉ E, aFull i = binaryActivation O i)
    (ρ k : ℕ) (hρ : 2 ≤ ρ) (hk : k ≤ ρ ^ 16) (hG : J.card ≤ k)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (hgap : k * (Real.sqrt δ + 2 * δ * C) < 1 / (4 * C)) :
    let rule := radialSchurRule P shape t J E r b h aFull hδ
    (trialLaw (fun _ _ => product (fun _ : P =>
      bernoulli ((ρ : ℝ) ^ 26)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ ρ by omega))))))
      (ρ ^ 43)).prob (fun w => rule.marksAfter (ρ ^ 43) w ≠ none) ≤
        Real.exp (-((ρ : ℝ) ^ 16)) := by
  let B := starIncidence P shape
  let R := B.submatrix id (fun i : J => i.val)
  let U := radialU E r b h
  let a := fun j => layerActivation aFull (U j)
  have hU (j : ℕ) : U j ⊆ E := Finset.filter_subset _ _
  have hcFull := hgood.background_control hs diam ho hd ht ht₁ htrans hm hc hz
    hδ.le (by linarith) hE ha hag
  have hbg (j : ℕ) := layer_background ho (hU j) hag
  have ha' (j : ℕ) (i : P) : a j i ∈ Set.Icc (0 : ℝ) 1 := layerActivation_mem ha (U j) i
  have hctrl (j : ℕ) := hgood.background_control hs diam ho hd ht ht₁ htrans hm hc hz
    hδ.le (by linarith) hE (ha' j) (hbg j).1
  have hEFull : ∀ i ∉ F, aFull i ≠ 0 → i ∈ E := by
    classical
    intro i hi hn
    by_contra he
    exact hn ((hag i he).trans (by simp [binaryActivation, show i ∉ O from fun ho' => hi (ho ho')]))
  have hsource (i : P) (hi : 1 + 2*h ≤ r i) := radial_source shape J hr
    (fun y hy => hg y (hJ hy)) hi hh
  have hΓ : 0 < (2 * (d : ℝ)) ^ 2 := by positivity
  have hprev (j k : ℕ) (hjk : j < k) (marks : Finset P) (g : J → ℝ) (x : P)
      (hchoice : chooseLayerField (schurField B t R (a j)).mulVecLin (U j) marks hδ =
        some (g, x)) (i : P) (hi : i ∈ U j ∩ boxBall x (2*h)) :
      Disjoint (U k) (boxBall i (2*h)) := by
    apply layer_previous hr hδ (by linarith) (hctrl j).1 (ha' j) (hbg j).2 (hctrl j).2.1
      (fun l hl => hsource l (by
        have hle : b ≤ layerStart b h j := by unfold layerStart; omega
        omega)) hjk hchoice hi
  have hlate (j k : ℕ) (hjk : j < k) (i : P) (hi : i ∈ U k) :
      (∀ y ∈ boxBall i (2*h), y ∈ E → y ∈ U j) ∧
      (∀ y ∈ boxBall i h, ∀ g : J, (B.transpose * R) y g = 0) := by
    have hrad := (Finset.mem_filter.mp hi).2
    have hsep := layer_separation (b := b) (h := h) hjk
    have hb' : b ≤ layerStart b h j := by unfold layerStart; omega
    exact ⟨radial_later hr (by omega), hsource i (by omega)⟩
  have hself (i : P) (hi : i ∈ E) : i ∈ boxBall i (2*h) := by
    rw [boxBall_mem]
    change cellDist _ _ ≤ _
    rw [cellDist_self]
    omega
  exact prob_schurMarkLayers_nonstop_le R U a aFull hC hδ hδ₁ hsmall
    (fun j => (hctrl j).1) hcFull.1 (gram_nonneg B (starIncidence_nonneg P shape)) hΓ
    (starGram_row_sum_le P shape) (fun x _ i hi y hy => box_near shape hh hi y hy)
    ha' ha (fun j => (hbg j).2) hEFull (fun j i hi => layerActivation_off aFull (U j) i hi)
    (fun j => (hctrl j).2.1) hcFull.2.1 hU hself hprev hlate
    ρ k hρ hk (by simpa using hG) hlarge hgap

end QuantumPercolation
