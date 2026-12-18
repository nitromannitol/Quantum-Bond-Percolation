import QuantumPercolation.FreezeInduction
import QuantumPercolation.Probability.CountingReadinessScales

/-! Exceptional sites and the whole newly frozen neighborhood at a ready parent. -/

namespace QuantumPercolation
open scoped ENat
open LatticeProb Finite
variable {d : ℕ}

noncomputable def exceptionalSites (C : Finset (CellIndex d)) (V : Set (CellIndex d)) : Finset (CellIndex d) := by
  classical
  exact C.filter (· ∈ V)

theorem mem_exceptionalSites {C : Finset (CellIndex d)} {V : Set (CellIndex d)} {i : CellIndex d} :
    i ∈ exceptionalSites C V ↔ i ∈ C ∧ i ∈ V := by
  classical
  simp [exceptionalSites]

theorem ready_parent {h L s : ℕ} (base : Site d) (hs : 0 < s) (hL : 1 ≤ L)
    (V F : Set (CellIndex d))
    (hready : (V ∩ (parentPlusBox base s L : Set (CellIndex d))).encard ≤
      (((h^(d+1))^16 : ℕ) : ℕ∞)) :
    let C := cellBox base s
    let G := exceptionalSites C V
    let F' := nextFrozen cellDist L ⌊(L:ℝ)^(13/20:ℝ)⌋₊ ((h^(d+1))^16) V F
    G ⊆ C ∧ G.card ≤ (h^(d+1))^16 ∧
      ∀ g ∈ G, ∀ x, (cellDist g x : ℝ) ≤ (L:ℝ)^(13/20:ℝ) → x ∈ F' := by
  intro C G F'
  have he : (parentPlusBox base s L : Set (CellIndex d)) =
      parentNeighborhood cellDist L C := by
    ext i
    exact mem_parentPlusBox base hs hL i
  rw [he] at hready
  refine ⟨fun _ hi => (mem_exceptionalSites.mp hi).1,?_,?_⟩
  · have hsub : (G : Set (CellIndex d)) ⊆ V ∩ parentNeighborhood cellDist L C := by
      intro x hx
      obtain ⟨hc,hv⟩ := mem_exceptionalSites.mp hx
      exact ⟨hv,x,hc,by simp⟩
    have hh := (Set.encard_mono hsub).trans hready
    rw [Set.encard_coe_eq_coe_finsetCard] at hh
    exact_mod_cast hh
  · intro g hg x hx
    obtain ⟨hc,hv⟩ := mem_exceptionalSites.mp hg
    exact ball_subset_nextFrozen_of_ready _ _ _ _ _ F _ hready hv hc (Nat.le_floor hx)

end QuantumPercolation
