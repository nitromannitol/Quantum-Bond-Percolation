import QuantumPercolation.Probability.ConditionalRadialProgram
import QuantumPercolation.Probability.ConditionalRadialSchur
import QuantumPercolation.Probability.ConditionalStripStop
import QuantumPercolation.Probability.CountingStopOrder

/-! The actual radial strip offer, stopping probability, and successful history. -/

namespace QuantumPercolation
open Matrix Finite FiniteLaw
open scoped Matrix

variable {d h D N b : ℕ} {P : Finset (OddSite d)} {E F G J : Finset P}
  {r : P → ℕ} {shape : StarPatterns d} {O : Set P} {z m t C δ : ℝ}

theorem exists_radial_strip_offer_stop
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
    (ρ k : ℕ) (hρ : 2 ≤ ρ) (hk : k ≤ ρ ^ 16) (hG : J.card ≤ k)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (hgap : k * (Real.sqrt δ + 2 * δ * C) < 1 / (4 * C))
    (hwidth : 10*h*ρ^43 ≤ ρ^44) (hball : ∀ x : P, (boxBall x (2*h)).card ≤ ρ)
    (old : Finset P) (hold : ∀ i, i ∈ old ↔ i ∉ E ∨ r i < b)
    (sample : P → Bool) (hsample : ∀ i ∉ E, bitActivation (sample i) = binaryActivation O i)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    let B := starIncidence P shape
    let R := B.submatrix id (fun i : J => i.val)
    let strip := radialStrip E r b (ρ^44)
    let θ : unitInterval := ⟨((ρ : ℝ)^26)⁻¹, by positivity,
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ ρ by omega)))⟩
    ∃ order : Fin strip.card ≃ strip, ∃ offer : Offer, ∃ bad : Word (Bool × Bool) strip.card → Prop,
      (∀ w, offerCount offer strip.card w ≤ ρ^44) ∧
      (wordLaw (markSample hq₀.le hq₁.le θ.2.1 θ.2.2) strip.card).prob bad ≤
        Real.exp (-((ρ : ℝ)^16)) ∧
      ∀ raw, ¬bad raw → ∃ j < ρ^43, ∃ M : Finset P,
        M = wordMarkedSites strip order offer raw ∧ M ⊆ E ∧
        (∀ i ∈ M, Disjoint (radialU E r b h j) (boxBall i (2*h))) ∧
        chooseLayerField (schurField B t R (layerActivation
          (originalStripActivation old strip sample order (fun i => (wordEquivFin (Bool × Bool) strip.card raw i).1))
          (radialU E r b h j))).mulVecLin (radialU E r b h j) M hδ = none := by
  classical
  intro B R strip θ
  obtain ⟨order, horder⟩ := exists_radial_order strip r
  let n := strip.card
  let aFull := fun originals : Fin n → Bool => originalStripActivation old strip sample order originals
  let rule := fun originals : Fin n → Bool => radialSchurRule P shape t J E r b h (aFull originals) hδ
  have ha (originals : Fin n → Bool) : ∀ i, aFull originals i ∈ Set.Icc (0 : ℝ) 1 :=
    wordActivation_mem_Icc old strip sample order ((wordEquivFin Bool n).symm originals) false
  have hag (originals : Fin n → Bool) : ∀ i ∉ E, aFull originals i = binaryActivation O i := by
    intro i hi
    have hiOld := (hold i).mpr (Or.inl hi)
    change wordActivation old strip sample order ((wordEquivFin Bool n).symm originals) false i = _
    simpa only [wordActivation, if_pos hiOld] using hsample i hi
  have hoff (originals : Fin n → Bool) (j : ℕ) (marks : Finset P) (g : J → ℝ) (x : P)
      (hchoice : chooseLayerField ((rule originals).field j marks) ((rule originals).untreated j) marks
        (rule originals).δ_pos = some (g, x)) :
      ∀ i ∈ (rule originals).offerSites j x, i ∈ E ∧
        layerStart b h j ≤ r i ∧ r i < layerStart b h j + 4*h :=
    radialSchurRule_offer_radius hgood hs diam ho hd ht ht₁ htrans hm hc hz hδ hδ₁
      hE hJ hr hg hb hh (aFull originals) (ha originals) (hag originals) j marks g x hchoice
  have hfield (j : ℕ) (v v' : Fin n → Bool)
      (hagree : ∀ i, r (order i).val < layerStart b h j → v i = v' i) (marks : Finset P) :
      (rule v).field j marks = (rule v').field j marks := by
    have he : layerActivation (aFull v) (radialU E r b h j) =
        layerActivation (aFull v') (radialU E r b h j) := by
      funext i
      by_cases hi : i ∈ radialU E r b h j
      · simp [layerActivation, hi]
      rw [← layerActivation_off (aFull v) (radialU E r b h j) i hi,
        ← layerActivation_off (aFull v') (radialU E r b h j) i hi]
      by_cases hiOld : i ∈ old
      · simp [aFull, originalStripActivation, wordActivation, hiOld]
      · by_cases hiStrip : i ∈ strip
        · have hiE := (mem_radialStrip.mp hiStrip).1
          have hri : r i < layerStart b h j := by
            by_contra! hh
            exact hi (Finset.mem_filter.mpr ⟨hiE, hh⟩)
          let p := order.symm ⟨i, hiStrip⟩
          have he : (order p).val = i := congrArg Subtype.val (order.apply_symm_apply ⟨i, hiStrip⟩)
          have hv := hagree p (by rwa [he])
          simp only [aFull, originalStripActivation, wordActivation, if_neg hiOld, dif_pos hiStrip,
            Equiv.apply_symm_apply]
          rw [show v (order.symm ⟨i, hiStrip⟩) = v' (order.symm ⟨i, hiStrip⟩) from hv]
        · simp [aFull, originalStripActivation, wordActivation, hiOld, hiStrip]
    change (schurField B t R (layerActivation (aFull v) (radialU E r b h j))).mulVecLin =
      (schurField B t R (layerActivation (aFull v') (radialU E r b h j))).mulVecLin
    rw [he]
  have hcap (v : Fin n → Bool) (j : ℕ) (x : P) : ((rule v).offerSites j x).card ≤ ρ := by
    change (radialU E r b h j ∩ boxBall x (2*h)).card ≤ ρ
    exact (Finset.card_le_card Finset.inter_subset_right).trans (hball x)
  let rounds := ρ^43
  have hrounds : 0 < rounds := radial_rounds_pos ρ hρ
  have hUeq (v v' : Fin n → Bool) : (rule v).untreated = (rule v').untreated := by
    exact (radialSchurRule_untreated (P := P) (shape := shape) (t := t) (J := J)
      (E := E) (r := r) (b := b) (h := h) (aFull v) hδ).trans
      (radialSchurRule_untreated (P := P) (shape := shape) (t := t) (J := J)
        (E := E) (r := r) (b := b) (h := h) (aFull v') hδ).symm
  have hWeq (v v' : Fin n → Bool) : (rule v).neighborhood = (rule v').neighborhood := by
    exact (radialSchurRule_neighborhood (P := P) (shape := shape) (t := t) (J := J)
      (E := E) (r := r) (b := b) (h := h) (aFull v) hδ).trans
      (radialSchurRule_neighborhood (P := P) (shape := shape) (t := t) (J := J)
        (E := E) (r := r) (b := b) (h := h) (aFull v') hδ).symm
  have hδeq (v v' : Fin n → Bool) : (rule v).δ = (rule v').δ := by
    exact (radialSchurRule_delta (P := P) (shape := shape) (t := t) (J := J)
      (E := E) (r := r) (b := b) (h := h) (aFull v) hδ).trans
      (radialSchurRule_delta (P := P) (shape := shape) (t := t) (J := J)
        (E := E) (r := r) (b := b) (h := h) (aFull v') hδ).symm
  have hprogram := exists_radial_strip_program (ι := P) (G := J → ℝ)
    (n := n) (L := rounds) (h := h) (b := b) (width := ρ^44)
    E r order horder hrounds (show 0 < h by omega) hwidth rule hUeq hWeq hδeq hfield hoff ρ hcap
  obtain ⟨layer, offer, hcap', heligible, hoffchoice⟩ := hprogram
  let q' : unitInterval := ⟨q, hq₀.le, hq₁.le⟩
  let bad := stripWordNonstop strip order rounds rule
  have hbad : (wordLaw (markSample hq₀.le hq₁.le θ.2.1 θ.2.2) n).prob bad ≤
      Real.exp (-((ρ : ℝ)^16)) := by
    refine prob_stripWordNonstop_le (n := n) strip order q' θ rounds rule
      (fun i => radialLayerNumber rounds b h (by positivity) (r i)) ?_ ?_
    · intro originals j hj marks g x hc' i hi
      obtain ⟨his, _, hj'⟩ := heligible originals j hj marks g x hc' i hi
      exact ⟨his, hj'⟩
    · intro originals
      exact prob_radialSchurRule_nonstop_le hgood hs diam ho hd ht ht₁ htrans hm hc hz
        hC hδ hδ₁ hsmall hE hJ hr hg hb hh (aFull originals) (ha originals) (hag originals)
        ρ k hρ hk hG hlarge hgap
  refine ⟨order, offer, bad, (fun w => (hcap' w).trans (by rw [← pow_succ])), hbad, ?_⟩
  intro raw hstop
  let originals := fun i => (wordEquivFin (Bool × Bool) n raw i).1
  let coins := stripCoins strip order (fun i => (wordEquivFin (Bool × Bool) n raw i).2)
  let Rrule := rule originals
  have hn : Rrule.marksAfter rounds (MarkLayers.repeatSiteCoins rounds coins) = none := by
    by_contra hn
    exact hstop hn
  obtain ⟨j, hj, marks, hmarks, hchoiceStop⟩ := Rrule.exists_stop_of_marksAfter_none coins rounds hn
  have hEq : wordMarkedSites strip order offer raw = marks := by
    apply wordMarkedSites_eq_at_strip_stop strip order Rrule layer offer raw j hj marks
      (hoffchoice raw) _ hmarks hchoiceStop
    intro k hk g x hchoice i hi
    obtain ⟨mk, hmk, _⟩ := Rrule.choiceAt_spec hchoice
    have hch : chooseLayerField (Rrule.field k mk) (Rrule.untreated k) mk Rrule.δ_pos =
        some (g, x) := by simpa only [MarkLayers.choiceAt, hmk] using hchoice
    obtain ⟨his, hidx, _⟩ := heligible originals k hk mk g x hch i hi
    exact ⟨his, hidx⟩
  let U := radialU E r b h j
  have hM : marks ⊆ E := Rrule.marksAfter_subset (fun _ => Finset.filter_subset _ _) j _ marks hmarks
  have hMdisj (i : P) (hi : i ∈ marks) : Disjoint U (boxBall i (2*h)) := by
    obtain ⟨k, hk, g, x, hchoice, hiOffer, _⟩ := (Rrule.mem_marksAfter_iff coins j marks hmarks i).mp hi
    obtain ⟨mk, hmk, _⟩ := Rrule.choiceAt_spec hchoice
    have hch : chooseLayerField (Rrule.field k mk) (Rrule.untreated k) mk Rrule.δ_pos =
        some (g, x) := by simpa only [MarkLayers.choiceAt, hmk] using hchoice
    obtain ⟨_, _, hir⟩ := hoff originals k mk g x hch i hiOffer
    have hsep := layer_separation (b := b) (h := h) hk
    apply Finset.disjoint_left.mpr
    intro y hy hyW
    have hyR := (Finset.mem_filter.mp hy).2
    have hdist := boxBall_mem.mp hyW
    have hrad := hr y i
    rw [show boxDistance P y i = boxDistance P i y from cellDist_comm _ _] at hrad
    omega
  let a := layerActivation (aFull originals) U
  have hchoice : chooseLayerField (schurField B t R a).mulVecLin U marks hδ = none := by
    change Rrule.choiceAt j (MarkLayers.repeatSiteCoins j coins) = none at hchoiceStop
    have hc : chooseLayerField (Rrule.field j marks) (Rrule.untreated j) marks Rrule.δ_pos = none :=
      by simpa only [MarkLayers.choiceAt, hmarks] using hchoiceStop
    change chooseLayerField (schurField B t R a).mulVecLin U marks hδ = none at hc
    exact hc
  exact ⟨j, hj, marks, hEq.symm, hM, hMdisj, hchoice⟩

end QuantumPercolation
