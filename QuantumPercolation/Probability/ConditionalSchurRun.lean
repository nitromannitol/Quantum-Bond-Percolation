import QuantumPercolation.Probability.ConditionalSchurLayer
import QuantumPercolation.Probability.ConditionalLayerHistory

/-! Actual layer run for the Schur fields and its rank bound. -/

namespace QuantumPercolation

open Matrix Finite FiniteLaw
open scoped Matrix

variable {e ι G : Type} [Fintype e] [Fintype ι] [Fintype G]
  [DecidableEq e] [DecidableEq ι]

/-- For a fixed original sample the background at layer j is fixed
before its mark coins are sampled. Marks affect the stopping decision. -/
noncomputable def schurMarkLayers (B : Matrix e ι ℝ) (t : ℝ) (R : Matrix e G ℝ)
    (a : ℕ → ι → ℝ) (U : ℕ → Finset ι) (W : ι → Finset ι)
    {δ : ℝ} (hδ : 0 < δ) : MarkLayers ι (G → ℝ) where
  field := fun j _ => (schurField B t R (a j)).mulVecLin
  untreated := U
  neighborhood := W
  δ := δ
  δ_pos := hδ

/-- The estimate of Section 5.2 for the Schur fields. The separation hypotheses express the
two deterministic radial facts for earlier offered sites and later
untreated sites. All other inputs are the free-site bound, background
unit, and numerical hypotheses of the paper. -/
theorem prob_schurMarkLayers_nonstop_le
    {B : Matrix e ι ℝ} (R : Matrix e G ℝ) {t A Γ δ : ℝ}
    {E F : Finset ι} {Q W : ι → Finset ι} (U : ℕ → Finset ι)
    (a : ℕ → ι → ℝ) (aFull : ι → ℝ)
    (hA : 1 ≤ A) (hδ : 0 < δ) (hs : δ ≤ 1/2)
    (hsmall : 2 * δ * A * (1 + 2 * A) ≤ 1 / 2)
    (hl : ∀ j, FreeSiteBound (gram B) t A Γ δ E F Q W (a j))
    (hlFull : FreeSiteBound (gram B) t A Γ δ E F Q W aFull)
    (hK : ∀ i j, 0 ≤ gram B i j) (hΓ : 0 < Γ)
    (hrow : ∀ i, ∑ j, gram B i j ≤ Γ)
    (hnear : ∀ x ∈ E, ∀ i ∈ Q x, ∀ j, gram B i j ≠ 0 → j ∈ W x)
    (ha : ∀ j i, a j i ∈ Set.Icc (0 : ℝ) 1) (haFull : ∀ i, aFull i ∈ Set.Icc (0 : ℝ) 1)
    (hE : ∀ j i, i ∉ F → a j i ≠ 0 → i ∈ E)
    (hEFull : ∀ i ∉ F, aFull i ≠ 0 → i ∈ E)
    (hd : ∀ j i, i ∉ U j → aFull i = a j i)
    (hunit : ∀ j, IsUnit (background B t (a j)))
    (hunitFull : IsUnit (background B t aFull))
    (hU : ∀ j, U j ⊆ E) (hself : ∀ i ∈ E, i ∈ W i)
    (hprevious : ∀ j k, j < k → ∀ marks g x,
      chooseLayerField (schurField B t R (a j)).mulVecLin (U j) marks hδ = some (g, x) →
      ∀ i ∈ U j ∩ W x, Disjoint (U k) (W i))
    (hlater : ∀ j k, j < k → ∀ i ∈ U k,
      (∀ y ∈ W i, y ∈ E → y ∈ U j) ∧ (∀ y ∈ Q i, ∀ g, (B.transpose * R) y g = 0))
    (ρ k : ℕ) (hρ : 2 ≤ ρ) (hk : k ≤ ρ ^ 16) (hG : Fintype.card G ≤ k)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (hgap : k * (Real.sqrt δ + 2 * δ * A) < 1 / (4 * A)) :
    let rule := schurMarkLayers B t R a U W hδ
    (trialLaw (fun _ _ => product (fun _ : ι =>
      bernoulli ((ρ : ℝ) ^ 26)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ ρ by omega))))))
      (ρ ^ 43)).prob (fun w => rule.marksAfter (ρ ^ 43) w ≠ none) ≤
        Real.exp (-((ρ : ℝ) ^ 16)) := by
  intro rule
  let T := schurField B t R aFull
  have layerSpec (j : ℕ) (past : Word (ι → Bool) j) (g : G → ℝ) (x : ι)
      (hc : rule.choiceAt j past = some (g, x)) :
      ∃ marks, rule.marksAfter j past = some marks ∧
        chooseLayerField (schurField B t R (a j)).mulVecLin (U j) marks hδ = some (g, x) ∧
        (∃ i ∈ rule.offerSites j x, 1 / (4 * A) ≤ |(T *ᵥ g) i|) ∧
        (∀ i ∈ marks, Disjoint (U j) (W i) → |(T *ᵥ g) i| ≤ Real.sqrt δ + 2 * δ * A) ∧
        (∀ i ∈ E, (∀ y ∈ W i, y ∈ E → y ∈ U j) →
          (∀ y ∈ Q i, ∀ k, (B.transpose * R) y k = 0) →
          |(T *ᵥ g) i| ≤ δ * (1 + 2 * A)) := by
    obtain ⟨marks, hm, _⟩ := rule.choiceAt_spec hc
    have hchoice : chooseLayerField (rule.field j marks) (rule.untreated j) marks rule.δ_pos =
        some (g, x) := by simpa only [MarkLayers.choiceAt, hm] using hc
    change chooseLayerField (schurField B t R (a j)).mulVecLin (U j) marks hδ =
      some (g, x) at hchoice
    have hM := rule.marksAfter_subset hU j past marks hm
    exact ⟨marks, hm, hchoice, schur_layer_bounds R (hl j) hlFull hK hΓ hrow hnear
      (ha j) haFull (hE j) hEFull (hd j) (hunit j) hunitFull
      hA hδ hs hsmall (hU j) hM (fun i hi => hself i (hU j hi)) hchoice⟩
  apply rule.prob_marksAfter_ne_none_le T.mulVecLin (1 / (4 * A)) ρ k hρ hk hlarge
  · intro j past g x hc
    obtain ⟨marks, hm, hc', hh, _⟩ := layerSpec j past g x hc
    exact hh
  · intro w _
    have hδ₁ : rule.δ ≤ 1 := by change δ ≤ 1; linarith
    apply rule.successTimes_card_le_of_field_bounds T _ w hG hδ₁ hgap
    · intro i j hij
      obtain ⟨hi, xi, hci, hoi, hcoin_i⟩ := rule.successfulLayerData_spec T (1 / (4 * A)) (ρ ^ 43) w i
      obtain ⟨hj, xj, hcj, hoj, hcoin_j⟩ := rule.successfulLayerData_spec T (1 / (4 * A)) (ρ ^ 43) w j
      obtain ⟨mi, hmi, hchi, _, hearly, _⟩ := layerSpec i.val
        (wordPrefix i.val (ρ ^ 43) hi.le w) _ _ hci
      obtain ⟨mj, hmj, hchj, _⟩ := layerSpec j.val
        (wordPrefix j.val (ρ ^ 43) hj.le w) _ _ hcj
      have hmem := rule.selected_mem_later_marks w hij hi.le hcj hoj hcoin_j hmi
      exact hearly _ hmem (hprevious j.val i.val hij mj _ xj hchj _ hoj)
    · intro i j hij
      obtain ⟨hi, xi, hci, hoi, hcoin_i⟩ := rule.successfulLayerData_spec T (1 / (4 * A)) (ρ ^ 43) w i
      obtain ⟨hj, xj, hcj, hoj, hcoin_j⟩ := rule.successfulLayerData_spec T (1 / (4 * A)) (ρ ^ 43) w j
      obtain ⟨mi, hmi, hchi, _, _, hlate⟩ := layerSpec i.val
        (wordPrefix i.val (ρ ^ 43) hi.le w) _ _ hci
      have hjU : (rule.successfulLayerData T (1 / (4 * A)) (ρ ^ 43) w j).2 ∈ U j.val :=
        (Finset.mem_inter.mp hoj).1
      obtain ⟨hW, hR⟩ := hlater i.val j.val hij _ hjU
      exact hlate _ (hU j.val hjU) hW hR

end QuantumPercolation
