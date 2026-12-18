import QuantumPercolation.RadialGeometry

/-! The deterministic layer facts for the actual normalized Schur selector. -/

namespace QuantumPercolation
open Matrix Finite
noncomputable section
variable {d h b j k : ℕ} {P : Finset (OddSite d)} {E F : Finset P}
  {r : P → ℕ} {i x : P} {t A Γ δ : ℝ} {a : P → ℝ}

def layerActivation {ι : Type} (a : ι → ℝ) (U : Finset ι) := (U : Set ι)ᶜ.indicator a

theorem layerActivation_off {ι : Type} (u : ι → ℝ) (U : Finset ι) (l : ι) (hl : l ∉ U) :
    u l = layerActivation u U l := (Set.indicator_of_mem (Set.mem_compl hl) _).symm

theorem layerActivation_mem {ι : Type} {u : ι → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (U : Finset ι) (l : ι) : layerActivation u U l ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hl : l ∈ U
  · simp [layerActivation,hl]
  rw [← layerActivation_off _ _ _ hl]
  exact hu l

variable {e I : Type} [Fintype e] [DecidableEq e] [Fintype I] {B : Matrix e P ℝ} {R : Matrix e I ℝ}

theorem layer_previous (hr : ∀ i j, r i ≤ r j + boxDistance P i j)
    (hδ : 0 < δ) (hs : δ < 1)
    (hl : FreeSiteBound (gram B) t A Γ δ E F
      (fun x => boxBall x h) (fun x => boxBall x (2*h)) a)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hE : ∀ i ∉ F, a i ≠ 0 → i ∈ E)
    (hu : IsUnit (background B t a))
    (hR : ∀ i, layerStart b h j + 2*h ≤ r i →
      ∀ y ∈ boxBall i h, ∀ g, (B.transpose * R) y g = 0)
    (hjk : j < k) {marks : Finset P} {g : I → ℝ}
    (hc : chooseLayerField (schurField B t R a).mulVecLin (radialU E r b h j) marks hδ =
      some (g,x)) (hi : i ∈ radialU E r b h j ∩ boxBall x (2*h)) :
    Disjoint (radialU E r b h k) (boxBall i (2*h)) := by
  have hrev (l n) : r l ≤ r n + boxDistance P n l := by
    rw [show boxDistance P n l = boxDistance P l n from cellDist_comm _ _]
    exact hr _ _
  obtain ⟨hx,hn,hxv,_⟩ := chooseLayerField_some_spec _ _ _ hδ hc
  refine radial_previous hrev hjk
    (maximizing_site_before hs hx hxv hn ?_) (Finset.mem_inter.mp hi).2
  intro l hl' hrad
  change |(schurField B t R a *ᵥ g) l| ≤ δ * fieldMax (radialU E r b h j) (schurField B t R a *ᵥ g)
  refine exterior_field hl ha hδ.le (Finset.mem_filter.mp hl').1
    (fun y hy hf hn' => radial_later hr hrad y hy (hE y hf hn')) ?_
  intro y hy
  rw [schurField_residual B t R hu g,Matrix.mulVec,dotProduct]
  simp [hR l hrad y hy]

end
end QuantumPercolation
