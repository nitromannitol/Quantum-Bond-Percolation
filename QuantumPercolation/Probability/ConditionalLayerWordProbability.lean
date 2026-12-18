import QuantumPercolation.Probability.ConditionalLayerCoins
import QuantumPercolation.Probability.ConditionalMarkAverage

/-! The layer stopping estimate on the exact original/mark word law
used for the entropy comparison. -/

namespace QuantumPercolation.FiniteLaw

variable {G : Type*} [AddCommMonoid G] [Module ℝ G]

/-- Nonstopping in the actual paired word of independent original and
mark bits. The field rule depends on the original sample. -/
noncomputable def layerWordNonstop (n rounds : ℕ)
    (rule : (Fin n → Bool) → MarkLayers (Fin n) G) (w : Word (Bool × Bool) n) : Prop :=
  let original := fun i => (wordEquivFin (Bool × Bool) n w i).1
  let coins := fun i => (wordEquivFin (Bool × Bool) n w i).2
  (rule original).marksAfter rounds (MarkLayers.repeatSiteCoins rounds coins) ≠ none

/-- The nonstopping estimate of Section 5.2 for the very same paired word used in
Section 5.4. The qualifying-site and rank bounds are conditional on each
fixed original sample, and then averaged over the original product. -/
theorem prob_layerWordNonstop_le (q : unitInterval) (n ρ k : ℕ) (hρ : 2 ≤ ρ)
    (hk : k ≤ ρ ^ 16) (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (rule : (Fin n → Bool) → MarkLayers (Fin n) G)
    (fullField : (Fin n → Bool) → G →ₗ[ℝ] (Fin n → ℝ)) (threshold : ℝ)
    (layer : Fin n → Fin (ρ ^ 43))
    (heligible : ∀ originals j marks g x,
      chooseLayerField ((rule originals).field j marks)
        ((rule originals).untreated j) marks (rule originals).δ_pos = some (g, x) →
      ∀ i ∈ (rule originals).offerSites j x, (layer i).val = j)
    (hhit : ∀ originals j past g x, (rule originals).choiceAt j past = some (g, x) →
      ∃ i ∈ (rule originals).offerSites j x, threshold ≤ |fullField originals g i|)
    (hrank : ∀ originals (w : Word (Fin n → Bool) (ρ ^ 43)),
      (rule originals).marksAfter (ρ ^ 43) w ≠ none →
      (successTimes ((rule originals).layerSuccess (fullField originals) threshold) (ρ ^ 43) w).card ≤ k) :
    let θ : unitInterval := ⟨((ρ : ℝ) ^ 26)⁻¹, by positivity,
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ ρ by omega)))⟩
    (wordLaw (markSample q.2.1 q.2.2 θ.2.1 θ.2.2) n).prob
        (layerWordNonstop n (ρ ^ 43) rule) ≤ Real.exp (-((ρ : ℝ) ^ 16)) := by
  intro θ
  apply prob_markSample_word_le q.2.1 q.2.2 θ.2.1 θ.2.2 n
  intro originals
  have he (coins : Fin n → Bool) :
      layerWordNonstop n (ρ ^ 43) rule
        ((wordEquivFin (Bool × Bool) n).symm (fun i => (originals i, coins i))) ↔
      (rule originals).marksAfter (ρ ^ 43) (MarkLayers.repeatSiteCoins (ρ ^ 43) coins) ≠ none := by
    unfold layerWordNonstop
    simp only [Equiv.apply_symm_apply]
  simp only [he]
  rw [(rule originals).prob_marksAfter_siteCoins_eq θ (ρ ^ 43) layer
    (fun j _ => heligible originals j)]
  exact (rule originals).prob_marksAfter_ne_none_le (fullField originals) threshold ρ k
    hρ hk hlarge (hhit originals) (hrank originals)

end QuantumPercolation.FiniteLaw
