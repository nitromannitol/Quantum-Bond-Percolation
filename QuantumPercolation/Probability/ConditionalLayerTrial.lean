import QuantumPercolation.Probability.ConditionalMarkCoins
import QuantumPercolation.Probability.ConditionalSelection

/-! Run the stopped layer algorithm for a fixed original strip sample.
Only the fresh mark coins are random in this representation. -/

namespace QuantumPercolation.FiniteLaw

variable {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [Module ℝ G]

/-- For a fixed original sample, the layer field depends on the original
values below the layer and on the marks already selected. -/
structure MarkLayers (ι G : Type*) [AddCommMonoid G] [Module ℝ G] where
  field : ℕ → Finset ι → G →ₗ[ℝ] (ι → ℝ)
  untreated : ℕ → Finset ι
  neighborhood : ι → Finset ι
  δ : ℝ
  δ_pos : 0 < δ

namespace MarkLayers

variable (rule : MarkLayers ι G)

/-- All sites offered a mark in a continued layer. -/
def offerSites (j : ℕ) (x : ι) : Finset ι :=
  rule.untreated j ∩ rule.neighborhood x

/-- The mark set after each layer, with none representing a stopped run.
Every offered coin is sampled, and every successful one is retained. -/
noncomputable def marksAfter : ∀ n, Word (ι → Bool) n → Option (Finset ι)
  | 0, _ => some ∅
  | n + 1, w =>
    match marksAfter n w.1 with
    | none => none
    | some marks =>
      match chooseLayerField (rule.field n marks) (rule.untreated n) marks rule.δ_pos with
      | none => none
      | some (_, x) => some (marks ∪ (rule.offerSites n x).filter (fun i => w.2 i = true))

/-- The input and maximizing site used before the fresh coins are read. -/
noncomputable def choiceAt (j : ℕ) (past : Word (ι → Bool) j) : Option (G × ι) :=
  match rule.marksAfter j past with
  | none => none
  | some marks => chooseLayerField (rule.field j marks) (rule.untreated j) marks rule.δ_pos

def layerActive (j : ℕ) (past : Word (ι → Bool) j) : Prop :=
  ∃ choice, rule.choiceAt j past = some choice

/-- A success is a marked offered site with a sufficiently large coordinate
in the fully sampled field at the chosen input. This test is used only to
analyze the run. -/
def layerSuccess (fullField : G →ₗ[ℝ] (ι → ℝ)) (threshold : ℝ)
    (j : ℕ) (past : Word (ι → Bool) j) (coins : ι → Bool) : Prop :=
  ∃ g x, rule.choiceAt j past = some (g, x) ∧
    ∃ i ∈ rule.offerSites j x, coins i = true ∧ threshold ≤ |fullField g i|

theorem marksAfter_succ_ne_none_iff (j : ℕ) (past : Word (ι → Bool) j) (coins : ι → Bool) :
    rule.marksAfter (j + 1) (past, coins) ≠ none ↔ rule.layerActive j past := by
  simp only [marksAfter, layerActive, choiceAt]
  cases rule.marksAfter j past with
  | none => simp
  | some marks =>
    cases h : chooseLayerField (rule.field j marks) (rule.untreated j) marks rule.δ_pos with
    | none => simp [h]
    | some z => rcases z with ⟨g, x⟩; simp [h]

theorem marksAfter_ne_none_iff (n : ℕ) (w : Word (ι → Bool) n) :
    rule.marksAfter n w ≠ none ↔ activeThrough rule.layerActive n w := by
  induction n with
  | zero => simp [marksAfter, activeThrough]
  | succ n ih =>
    rcases w with ⟨past, coins⟩
    rw [marksAfter_succ_ne_none_iff, activeThrough, ← ih]
    exact ⟨fun h => ⟨fun he => by simp [layerActive, choiceAt, he] at h, h⟩, And.right⟩

/-- An active layer has the actual normalized witness used to define its
offered set. The current mark set is the one already in the history. -/
theorem choiceAt_spec {j : ℕ} {past : Word (ι → Bool) j} {g : G} {x : ι}
    (hchoice : rule.choiceAt j past = some (g, x)) :
    ∃ marks, rule.marksAfter j past = some marks ∧ x ∈ rule.untreated j ∧
      fieldMax (rule.untreated j) (rule.field j marks g) = 1 ∧
      |rule.field j marks g x| = 1 ∧ fieldMax marks (rule.field j marks g) < Real.sqrt rule.δ := by
  unfold choiceAt at hchoice
  cases h : rule.marksAfter j past with
  | none => simp [h] at hchoice
  | some marks =>
    simp only [h] at hchoice
    exact ⟨marks, rfl, chooseLayerField_some_spec _ _ _ _ hchoice⟩

variable [Fintype ι]

/-- The estimate of Section 5.2 conditional on all original bits. The lower bound on success
uses one qualifying site from deterministic transfer; the rank cap
applies to successes recorded on any run that has not stopped. -/
theorem prob_marksAfter_ne_none_le (fullField : G →ₗ[ℝ] (ι → ℝ)) (threshold : ℝ)
    (ρ k : ℕ) (hρ : 2 ≤ ρ) (hk : k ≤ ρ ^ 16)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (hhit : ∀ j past g x, rule.choiceAt j past = some (g, x) →
      ∃ i ∈ rule.offerSites j x, threshold ≤ |fullField g i|)
    (hrank : ∀ w : Word (ι → Bool) (ρ ^ 43), rule.marksAfter (ρ ^ 43) w ≠ none →
      (successTimes (rule.layerSuccess fullField threshold) (ρ ^ 43) w).card ≤ k) :
    (trialLaw (fun _ _ => product (fun _ : ι =>
      bernoulli ((ρ : ℝ) ^ 26)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ ρ by omega))))))
      (ρ ^ 43)).prob (fun w => rule.marksAfter (ρ ^ 43) w ≠ none) ≤
        Real.exp (-((ρ : ℝ) ^ 16)) := by
  let θ : unitInterval :=
    ⟨((ρ : ℝ) ^ 26)⁻¹, by positivity,
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ ρ by omega)))⟩
  let sample : ∀ j, Word (ι → Bool) j → FiniteLaw (ι → Bool) :=
    fun _ _ => product (fun _ : ι => bernoulli θ θ.2.1 θ.2.2)
  have hstep j past (ha : rule.layerActive j past) :
      ((ρ : ℝ) ^ 26)⁻¹ ≤ (sample j past).prob (rule.layerSuccess fullField threshold j past) := by
    obtain ⟨⟨g, x⟩, ha⟩ := ha
    obtain ⟨i, hi, hlarge⟩ := hhit j past g x ha
    change (θ : ℝ) ≤ (sample j past).prob (rule.layerSuccess fullField threshold j past)
    rw [← prob_product_bernoulli_eval θ i]
    exact (sample j past).prob_mono fun coins hcoin =>
      ⟨g, x, ha, i, hi, hcoin, hlarge⟩
  have h := prob_activeThrough_le_exp sample rule.layerActive (rule.layerSuccess fullField threshold)
    ρ k hρ hk hlarge hstep
    (fun w hw => hrank w ((rule.marksAfter_ne_none_iff _ w).mpr hw))
  change (trialLaw sample (ρ ^ 43)).prob (fun w => rule.marksAfter (ρ ^ 43) w ≠ none) ≤ _
  simpa only [rule.marksAfter_ne_none_iff] using h

end MarkLayers
end QuantumPercolation.FiniteLaw
