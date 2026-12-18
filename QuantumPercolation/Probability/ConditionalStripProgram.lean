import QuantumPercolation.Probability.ConditionalPredictableLayer
import QuantumPercolation.Probability.ConditionalMarkAverage

/-! The layer program on a finite strip in the full parent. Sites
outside the strip receive no mark coin and are never offered. -/

namespace QuantumPercolation.FiniteLaw

variable {ι G : Type*} [DecidableEq ι] [Fintype ι]
  [AddCommMonoid G] [Module ℝ G] {n L : ℕ}

def stripCoins (strip : Finset ι) (order : Fin n ≃ strip) (coins : Fin n → Bool) : ι → Bool :=
  fun i => if hi : i ∈ strip then coins (order.symm ⟨i, hi⟩) else false

omit [Fintype ι] in
theorem stripCoins_apply (strip : Finset ι) (order : Fin n ≃ strip) (coins : Fin n → Bool)
    (i : Fin n) : stripCoins strip order coins (order i).val = coins i := by
  unfold stripCoins
  rw [dif_pos (order i).property]
  change coins (order.symm (order i)) = _
  rw [Equiv.symm_apply_apply]

/-- Enumerate offered sites in the actual strip with the same index
order as the paired original/coin word. -/
noncomputable def stripOfferIndices (strip : Finset ι) (order : Fin n ≃ strip)
    (offered : Finset ι) : Finset ℕ :=
  (Finset.univ.filter (fun i => (order i).val ∈ offered)).map ⟨Fin.val, Fin.val_injective⟩

omit [Fintype ι] in
theorem mem_stripOfferIndices_iff (strip : Finset ι) (order : Fin n ≃ strip)
    (offered : Finset ι) (i : Fin n) :
    i.val ∈ stripOfferIndices strip order offered ↔ (order i).val ∈ offered := by
  unfold stripOfferIndices
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, he⟩
    have h : j = i := Fin.ext he
    exact h ▸ hj
  · exact fun hi => ⟨i, hi, rfl⟩

omit [Fintype ι] in
theorem card_stripOfferIndices_le (strip : Finset ι) (order : Fin n ≃ strip)
    (offered : Finset ι) : (stripOfferIndices strip order offered).card ≤ offered.card := by
  unfold stripOfferIndices
  rw [Finset.card_map]
  let f : Fin n ↪ ι := order.toEmbedding.trans (Function.Embedding.subtype (· ∈ strip))
  rw [← Finset.card_map f]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact (Finset.mem_filter.mp hj).2

noncomputable def stripWordChoose (strip : Finset ι) (order : Fin n ≃ strip)
    (rule : (Fin n → Bool) → MarkLayers ι G)
    (start : Fin L → ℕ) (j : Fin L) (past : Word (Bool × Bool) (start j)) : Finset ℕ :=
  let sample := prefixSamples n (start j) past
  let R := rule (fun i => (sample i).1)
  let coins := stripCoins strip order (fun i => (sample i).2)
  match R.choiceAt j.val (MarkLayers.repeatSiteCoins j.val coins) with
  | none => ∅
  | some (_, x) => stripOfferIndices strip order (R.offerSites j.val x)

noncomputable def stripWordOffer (strip : Finset ι) (order : Fin n ≃ strip)
    (rule : (Fin n → Bool) → MarkLayers ι G)
    (layer : ℕ → Fin L) (start : Fin L → ℕ) (hstart : ∀ i, start (layer i) ≤ i) : Offer :=
  layerOffer layer start hstart (stripWordChoose strip order rule start)

omit [Fintype ι] in
theorem offerCount_stripWordOffer_le (strip : Finset ι) (order : Fin n ≃ strip)
    (rule : (Fin n → Bool) → MarkLayers ι G)
    (layer : ℕ → Fin L) (start : Fin L → ℕ) (hstart : ∀ i, start (layer i) ≤ i)
    (B : ℕ) (hcap : ∀ originals j x, ((rule originals).offerSites j x).card ≤ B)
    (w : Word (Bool × Bool) n) :
    offerCount (stripWordOffer strip order rule layer start hstart) n w ≤ L * B := by
  apply offerCount_layerOffer_le layer start hstart _ B
  intro j past
  dsimp only [stripWordChoose]
  split
  · simp
  · exact (card_stripOfferIndices_le _ _ _).trans (hcap _ _ _)

omit [Fintype ι] in
/-- The predictable offer uses the full-parent layer choice but tests
membership only in the actual finite strip. -/
theorem stripWordOffer_eq_choice (strip : Finset ι) (order : Fin n ≃ strip)
    (rule : (Fin n → Bool) → MarkLayers ι G)
    (layer : ℕ → Fin L) (start : Fin L → ℕ) (hstart : ∀ i, start (layer i) ≤ i)
    (hU : ∀ a b, (rule a).untreated = (rule b).untreated)
    (hW : ∀ a b, (rule a).neighborhood = (rule b).neighborhood)
    (hδ : ∀ a b, (rule a).δ = (rule b).δ)
    (hfield : ∀ j : Fin L, ∀ a b, (∀ x : Fin n, x.val < start j → a x = b x) →
      ∀ k ≤ j.val, ∀ marks, (rule a).field k marks = (rule b).field k marks)
    (hbefore : ∀ j : Fin L, ∀ a k, k < j.val → ∀ marks g x,
      chooseLayerField ((rule a).field k marks) ((rule a).untreated k) marks
        (rule a).δ_pos = some (g, x) →
      ∀ i ∈ (rule a).offerSites k x, ∃ hi : i ∈ strip, (order.symm ⟨i, hi⟩).val < start j)
    (w : Word (Bool × Bool) n) (i : Fin n) :
    let samples := wordEquivFin (Bool × Bool) n w
    let R := rule (fun j => (samples j).1)
    let coins := stripCoins strip order (fun j => (samples j).2)
    stripWordOffer strip order rule layer start hstart i.val (wordPrefix i.val n i.isLt.le w) = true ↔
      ∃ g x, R.choiceAt (layer i.val).val (MarkLayers.repeatSiteCoins (layer i.val).val coins) =
        some (g, x) ∧ (order i).val ∈ R.offerSites (layer i.val).val x := by
  intro samples R coins
  let j := layer i.val
  let observed := wordPrefix (start j) n ((hstart i.val).trans i.isLt.le) w
  let localSamples := prefixSamples n (start j) observed
  let localR := rule (fun i => (localSamples i).1)
  let localCoins := stripCoins strip order (fun i => (localSamples i).2)
  have hagree : ∀ x : Fin n, x.val < start j → localSamples x = samples x :=
    prefixSamples_wordPrefix n (start j) ((hstart i.val).trans i.isLt.le) w
  have hc := MarkLayers.choiceAt_repeatSiteCoins_congr localR R
    (hU _ _) (hW _ _) (hδ _ _) j.val localCoins coins
    (hfield j _ _ (fun x hx => congrArg Prod.fst (hagree x hx)))
    (by
      intro k hk marks g x hchoose y hy
      obtain ⟨hyS, hlt⟩ := hbefore j _ k hk marks g x hchoose y hy
      change stripCoins strip order _ y = stripCoins strip order _ y
      simp only [stripCoins, dif_pos hyS]
      exact congrArg Prod.snd (hagree _ hlt))
  unfold stripWordOffer layerOffer
  rw [MarkLayers.wordPrefix_trans (hstart i.val) i.isLt.le]
  change decide (i.val ∈ stripWordChoose strip order rule start j observed) = true ↔ _
  rw [decide_eq_true_eq]
  unfold stripWordChoose
  change i.val ∈ (match localR.choiceAt j.val (MarkLayers.repeatSiteCoins j.val localCoins) with
    | none => ∅
    | some (_, x) => stripOfferIndices strip order (localR.offerSites j.val x)) ↔ _
  rw [hc.2]
  have hoffer (x : ι) : localR.offerSites j.val x = R.offerSites j.val x := by
    unfold MarkLayers.offerSites
    rw [hU, hW]
  cases hc' : R.choiceAt j.val (MarkLayers.repeatSiteCoins j.val coins) with
  | none => simp
  | some gx =>
    obtain ⟨g, x⟩ := gx
    simp only [hoffer, mem_stripOfferIndices_iff, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun hi => ⟨g, x, ⟨rfl, rfl⟩, hi⟩
    · rintro ⟨g', x', he, hi⟩
      rw [← he.2] at hi
      exact hi

/-- Assigning independent coins only to the actual strip gives exactly
the same nonstopping probability as drawing whole-parent arrays. -/
theorem prob_marksAfter_stripCoins_eq (strip : Finset ι) (order : Fin n ≃ strip)
    (R : MarkLayers ι G) (θ : unitInterval) (rounds : ℕ)
    (layer : ι → Fin rounds)
    (heligible : ∀ j < rounds, ∀ marks g x,
      chooseLayerField (R.field j marks) (R.untreated j) marks R.δ_pos = some (g, x) →
      ∀ i ∈ R.offerSites j x, i ∈ strip ∧ (layer i).val = j) :
    (product (fun _ : Fin n => bernoulli θ θ.2.1 θ.2.2)).prob
      (fun coins => R.marksAfter rounds (MarkLayers.repeatSiteCoins rounds (stripCoins strip order coins)) ≠ none) =
    (trialLaw (fun _ _ => product (fun _ : ι => bernoulli θ θ.2.1 θ.2.2)) rounds).prob
      (fun w => R.marksAfter rounds w ≠ none) := by
  let read := fun coins : ι → Bool => fun i : Fin n => coins (order i).val
  have hread := product_bernoulli_map_injective θ (fun i => (order i).val)
    (fun i j h => order.injective (Subtype.ext h))
  rw [← hread, prob_map, ← R.prob_marksAfter_siteCoins_eq θ rounds layer
    (fun j hj marks g x hc i hi => (heligible j hj marks g x hc i hi).2)]
  apply congrArg (product (fun _ : ι => bernoulli θ θ.2.1 θ.2.2)).prob
  funext coins
  apply propext
  have h := MarkLayers.choiceAt_repeatSiteCoins_congr R R rfl rfl rfl rounds
    (stripCoins strip order (read coins)) coins (fun _ _ _ => rfl)
    (by
      intro j hj marks g x hc i hi
      have his := (heligible j hj marks g x hc i hi).1
      change stripCoins strip order (read coins) i = coins i
      rw [stripCoins, dif_pos his]
      change coins (order (order.symm ⟨i, his⟩)).val = _
      rw [Equiv.apply_symm_apply])
  change R.marksAfter rounds (MarkLayers.repeatSiteCoins rounds (stripCoins strip order (read coins))) ≠ none ↔ _
  rw [h.1]

/-- Nonstopping for the full-parent layer process, evaluated using an
original/mark word indexed only by the strip. -/
noncomputable def stripWordNonstop (strip : Finset ι) (order : Fin n ≃ strip)
    (rounds : ℕ) (rule : (Fin n → Bool) → MarkLayers ι G)
    (w : Word (Bool × Bool) n) : Prop :=
  let sample := wordEquivFin (Bool × Bool) n w
  let R := rule (fun i => (sample i).1)
  let coins := stripCoins strip order (fun i => (sample i).2)
  R.marksAfter rounds (MarkLayers.repeatSiteCoins rounds coins) ≠ none

/-- Average the fixed-original bound under exactly the paired word law
whose forced output is used in the entropy comparison. -/
theorem prob_stripWordNonstop_le (strip : Finset ι) (order : Fin n ≃ strip)
    (q θ : unitInterval) (rounds : ℕ) (rule : (Fin n → Bool) → MarkLayers ι G)
    (layer : ι → Fin rounds)
    (heligible : ∀ originals, ∀ j < rounds, ∀ marks g x,
      chooseLayerField ((rule originals).field j marks) ((rule originals).untreated j) marks
        (rule originals).δ_pos = some (g, x) →
        ∀ i ∈ (rule originals).offerSites j x, i ∈ strip ∧ (layer i).val = j)
    {ε : ℝ}
    (hprob : ∀ originals,
      (trialLaw (fun _ _ => product (fun _ : ι => bernoulli θ θ.2.1 θ.2.2)) rounds).prob
      (fun w => (rule originals).marksAfter rounds w ≠ none) ≤ ε) :
    (wordLaw (markSample q.2.1 q.2.2 θ.2.1 θ.2.2) n).prob
      (stripWordNonstop strip order rounds rule) ≤ ε := by
  apply prob_markSample_word_le q.2.1 q.2.2 θ.2.1 θ.2.2 n
  intro originals
  have he (coins : Fin n → Bool) :
      stripWordNonstop strip order rounds rule
        ((wordEquivFin (Bool × Bool) n).symm (fun i => (originals i, coins i))) ↔
      (rule originals).marksAfter rounds
        (MarkLayers.repeatSiteCoins rounds (stripCoins strip order coins)) ≠ none := by
    unfold stripWordNonstop
    simp only [Equiv.apply_symm_apply]
  simp only [he]
  rw [prob_marksAfter_stripCoins_eq strip order (rule originals) θ rounds layer (heligible originals)]
  exact hprob originals

end QuantumPercolation.FiniteLaw
