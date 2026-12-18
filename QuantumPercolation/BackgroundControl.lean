import QuantumPercolation.LayerGeometry
import QuantumPercolation.Finite.RestoredCount

/-! Uniform background control at a transcendental test level for an actual parent box. -/

namespace QuantumPercolation
open Matrix Finite
noncomputable section
variable {d h D N : ℕ} {P : Finset (OddSite d)}
  {F E G : Finset P} {O : Set P} {a : P → ℝ} {b : StarPatterns d}
  {z m t C δ : ℝ}

theorem layer_background {ι : Type} {E U F : Finset ι} {O : Set ι}
    (hof : O ⊆ (F : Set ι)) (hu : U ⊆ E)
    {a : ι → ℝ} (ha : ∀ i ∉ E, a i = binaryActivation O i) :
    (∀ i ∉ E, layerActivation a U i = binaryActivation O i) ∧
      (∀ i ∉ F, layerActivation a U i ≠ 0 → i ∈ E) := by
  classical
  have h (i) (hi : i ∉ E) : layerActivation a U i = binaryActivation O i :=
    (layerActivation_off _ _ _ (fun h => hi (hu h))).symm.trans (ha i hi)
  refine ⟨h,fun i hi hn => ?_⟩
  by_contra he
  exact hn ((h i he).trans (by simp [binaryActivation, show i ∉ O from fun ho => hi (hof ho)]))

theorem GoodChildren.background_control
    (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) (F : Set P) i =
      frozenLabel (boxDistance P) (F : Set P) j → boxDistance P i j ≤ D)
    (ho : O ⊆ (F : Set P)) (hd : 0 < d) (ht : t ∈ testWindow h z)
    (ht₁ : 1 ≤ t) (htrans : Transcendental ℚ t) (hm : 0 ≤ m)
    (hc : forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) ≤ C / (4*((2*(d:ℝ))^2)))
    (hz : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m 0 (h/8) ≤ δ)
    (hδ : 0 ≤ δ) (hsmall : δ < 1) (hE : ∀ i ∈ E, i ∉ G ∧ i ∉ F)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hag : ∀ i ∉ E, a i = binaryActivation O i) :
    let B := starIncidence P b
    FreeSiteBound (gram B) t C ((2*(d:ℝ))^2) δ E F
      (fun x => boxBall x h) (fun x => boxBall x (2*h)) a ∧
    IsUnit (background B t a) ∧
    negativeIndex (background B t a) = negativeIndex (background B t (binaryActivation O)) := by
  classical
  intro B
  have hl (u : P → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
      (hagrees : ∀ i ∉ E, u i = binaryActivation O i) :
      FreeSiteBound (gram B) t C ((2*(d:ℝ))^2) δ E F
        (fun x => boxBall x h) (fun x => boxBall x (2*h)) u := by
    have he (i) (hi : i ∈ F) : u i = binaryActivation O i :=
      hagrees i (fun hi' => (hE i hi').2 hi)
    exact hgood.free_bound hs diam ho hu (fun i hi => (he i (ho hi)).trans
      (by simp [binaryActivation,hi])) (fun i hi hn => (he i hi).trans
        (by simp [binaryActivation,hn])) hd ht ht₁ hm hc hz rfl hE
  exact ⟨hl a ha hag,background_cube_unit_and_negativeIndex_eq B O
    (fun _ h => Or.inl (ho h)) hδ hsmall
    (background_binary_unit_of_transcendental (starIncidenceInt P b) O htrans) hl a ha hag⟩

end
end QuantumPercolation
