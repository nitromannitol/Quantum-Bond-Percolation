import QuantumPercolation.Probability.ConditionalForcedSites
import QuantumPercolation.Probability.ConditionalFiniteMeasure
import QuantumPercolation.Probability.ConditionalBlocks

/-! A coin per site gives the same stopped run as independent arrays
sampled one layer at a time, because eligibility is confined to its
deterministic layer. -/

open MeasureTheory ProbabilityTheory

namespace QuantumPercolation.FiniteLaw

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem trialLaw_const_eq_wordLaw {α : Type*} [Fintype α] (P : FiniteLaw α) (n : ℕ) :
    trialLaw (fun _ _ => P) n = wordLaw P n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trialLaw, wordLaw, ih]

theorem product_bernoulli_map_injective {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : unitInterval) (f : ι → κ) (hf : Function.Injective f) :
    (product (fun _ : κ => bernoulli q q.2.1 q.2.2)).map (fun w i => w (f i)) =
      product (fun _ : ι => bernoulli q q.2.1 q.2.2) := by
  let μ := fun _ : κ => bernoulliMeasure true false q
  let ν := fun _ : ι => bernoulliMeasure true false q
  have hmap := infinitePi_map_injective (μ := μ) f hf
  have h₁ : ofMeasure (Measure.infinitePi μ) =
      product (fun _ : κ => bernoulli q q.2.1 q.2.2) := by
    rw [ofMeasure_infinitePi]
    simp only [μ, ofMeasure_bernoulli]
  have h₂ : ofMeasure (Measure.infinitePi ν) =
      product (fun _ : ι => bernoulli q q.2.1 q.2.2) := by
    rw [ofMeasure_infinitePi]
    simp only [ν, ofMeasure_bernoulli]
  rw [← h₁, ← h₂]
  apply FiniteLaw.ext
  intro w
  have hmeas : Measurable (fun x : κ → Bool => fun i => x (f i)) := by fun_prop
  have hset : MeasurableSet ({w} : Set (ι → Bool)) := measurableSet_singleton _
  have he : (ofMeasure (Measure.infinitePi μ)).prob
        (fun x => (fun i => x (f i)) = w) = (Measure.infinitePi ν).real {w} := by
    rw [ofMeasure_prob]
    change (Measure.infinitePi μ).real ((fun x : κ → Bool => fun i => x (f i)) ⁻¹' {w}) = _
    rw [← map_measureReal_apply hmeas hset, hmap]
  rw [mass_map_eq_prob]
  exact he

/-- Flatten the independent array at each round into a single product
indexed by the round and the site. -/
theorem wordLaw_map_round_site (q : unitInterval) (n : ℕ) :
    (wordLaw (product (fun _ : ι => bernoulli q q.2.1 q.2.2)) n).map
      (fun w (ji : Fin n × ι) => wordEquivFin (ι → Bool) n w ji.1 ji.2) =
      product (fun _ : Fin n × ι => bernoulli q q.2.1 q.2.2) := by
  let e : Word (ι → Bool) n ≃ (Fin n × ι → Bool) :=
    (wordEquivFin (ι → Bool) n).trans (Equiv.curry _ _ _).symm
  apply FiniteLaw.ext
  intro w
  change ((wordLaw (product (fun _ : ι => bernoulli q q.2.1 q.2.2)) n).map e).mass w = _
  rw [mass_map_equiv, wordLaw_mass_eq_prod]
  change (∏ j, ∏ i, (bernoulli q q.2.1 q.2.2).mass
      (wordEquivFin (ι → Bool) n ((wordEquivFin (ι → Bool) n).symm
        (fun j i => w (j, i))) j i)) =
      ∏ ji : Fin n × ι, (bernoulli q q.2.1 q.2.2).mass (w ji)
  simp only [Equiv.apply_symm_apply, Fintype.prod_prod_type]

namespace MarkLayers

variable {G : Type*} [AddCommMonoid G] [Module ℝ G]
  (rule : MarkLayers ι G)

omit [Fintype ι] in
/-- The stopped run only depends on the coin values on its actual
deterministic layers. -/
theorem marksAfter_eq_of_layer_agree (layer : ι → ℕ) :
    ∀ n, (∀ j < n, ∀ marks g x, chooseLayerField (rule.field j marks)
      (rule.untreated j) marks rule.δ_pos = some (g, x) →
      ∀ i ∈ rule.offerSites j x, layer i = j) → ∀ (w w' : Word (ι → Bool) n),
      (∀ j : Fin n, ∀ i, layer i = j.val →
        wordEquivFin (ι → Bool) n w j i = wordEquivFin (ι → Bool) n w' j i) →
      rule.marksAfter n w = rule.marksAfter n w' := by
  intro n
  induction n with
  | zero => intro _ w w' _; rfl
  | succ n ih =>
    intro heligible w w' hagree
    have hprev : rule.marksAfter n w.1 = rule.marksAfter n w'.1 := by
      apply ih
      · intro j hj
        exact heligible j (by omega)
      intro j i hi
      have h := hagree j.castSucc i hi
      rw [wordEquivFin_apply_castSucc, wordEquivFin_apply_castSucc] at h
      exact h
    simp only [marksAfter, hprev]
    cases hmark : rule.marksAfter n w'.1 with
    | none => rfl
    | some marks =>
      cases hc : chooseLayerField (rule.field n marks) (rule.untreated n) marks rule.δ_pos with
      | none => simp only [hc]
      | some data =>
        obtain ⟨g, x⟩ := data
        simp only [hc, Option.some.injEq]
        apply congrArg (marks ∪ ·)
        ext i
        simp only [Finset.mem_filter]
        apply and_congr_right
        intro hi
        have h := hagree (Fin.last n) i (heligible n (by omega) marks g x hc i hi)
        rw [wordEquivFin_apply_last, wordEquivFin_apply_last] at h
        rw [h]

/-- Represent the per-site coin sample as a word of constant layer
arrays. Values reused outside a site's assigned layer are never read. -/
def repeatSiteCoins (n : ℕ) (coins : ι → Bool) : Word (ι → Bool) n :=
  (wordEquivFin (ι → Bool) n).symm (fun _ => coins)

/-- The probability of reaching the end of the actual run is identical
when a single independent coin is assigned to every site. -/
theorem prob_marksAfter_siteCoins_eq (q : unitInterval) (n : ℕ)
    (layer : ι → Fin n)
    (heligible : ∀ j < n, ∀ marks g x, chooseLayerField (rule.field j marks)
      (rule.untreated j) marks rule.δ_pos = some (g, x) →
      ∀ i ∈ rule.offerSites j x, (layer i).val = j) :
    (product (fun _ : ι => bernoulli q q.2.1 q.2.2)).prob
      (fun coins => rule.marksAfter n (repeatSiteCoins n coins) ≠ none) =
    (trialLaw (fun _ _ => product (fun _ : ι => bernoulli q q.2.1 q.2.2)) n).prob
      (fun w => rule.marksAfter n w ≠ none) := by
  let P := product (fun _ : ι => bernoulli q q.2.1 q.2.2)
  let W := wordLaw P n
  let pick := fun i : ι => (layer i, i)
  let flatten := fun w (ji : Fin n × ι) => wordEquivFin (ι → Bool) n w ji.1 ji.2
  let readCoins := fun w i => flatten w (pick i)
  let event := fun coins => rule.marksAfter n (repeatSiteCoins n coins) ≠ none
  have hinj : Function.Injective pick := fun _ _ h => congrArg Prod.snd h
  have hlaw : W.map readCoins = P := by
    have hflat : W.map flatten = product (fun _ : Fin n × ι =>
        bernoulli q q.2.1 q.2.2) := wordLaw_map_round_site q n
    have hcomp : W.map readCoins = (W.map flatten).map (fun w i => w (pick i)) := by
      apply FiniteLaw.ext
      intro w
      rw [mass_map_eq_prob, mass_map_eq_prob, prob_map]
      rfl
    rw [hcomp, hflat, product_bernoulli_map_injective q pick hinj]
  rw [trialLaw_const_eq_wordLaw]
  change P.prob event = W.prob _
  rw [← hlaw, prob_map]
  apply congrArg W.prob
  funext w
  apply propext
  have h := rule.marksAfter_eq_of_layer_agree (fun i => (layer i).val) n heligible w
    (repeatSiteCoins n (readCoins w)) (by
      intro j i hi
      have he : layer i = j := Fin.ext hi
      change wordEquivFin (ι → Bool) n w j i =
        wordEquivFin (ι → Bool) n ((wordEquivFin (ι → Bool) n).symm (fun _ => readCoins w)) j i
      rw [Equiv.apply_symm_apply]
      change _ = wordEquivFin (ι → Bool) n w (layer i) i
      rw [he])
  change rule.marksAfter n (repeatSiteCoins n (readCoins w)) ≠ none ↔ rule.marksAfter n w ≠ none
  rw [h]

end MarkLayers
end QuantumPercolation.FiniteLaw
