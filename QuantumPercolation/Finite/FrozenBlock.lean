import QuantumPercolation.Finite.GapScales
import QuantumPercolation.Finite.BinaryBlocks
import QuantumPercolation.ScaleTest

/-! The size of every tested block in the proof of Lemma 6.1. -/

namespace QuantumPercolation.Finite

open Relation

variable {d : ℕ}

/-- A distance-two component avoids the newly frozen region only when
its paths are already paths in the previous frozen set. -/
theorem connected_old_of_avoids_new {F R : Set (CellIndex d)}
    {y x : (F ∪ R : Set (CellIndex d))}
    (havoid : ∀ z : (F ∪ R : Set (CellIndex d)),
      EqvGen (FrozenStep cellDist (F ∪ R)) y z → z.val ∉ R)
    (hconn : EqvGen (FrozenStep cellDist (F ∪ R)) y x) :
    ∃ hy : y.val ∈ F, ∃ hx : x.val ∈ F,
      EqvGen (FrozenStep cellDist F) ⟨y.val, hy⟩ ⟨x.val, hx⟩ := by
  let yo : F := ⟨y.val, y.property.resolve_right (havoid y (EqvGen.refl y))⟩
  letI : Std.Symm (FrozenStep cellDist (F ∪ R)) := ⟨fun x z h => by
    change cellDist z.val x.val ≤ 2
    rwa [cellDist_comm z.val x.val]⟩
  have hp : ReflTransGen (FrozenStep cellDist (F ∪ R)) y x := by
    rwa [← EqvGen.eqvGen_eq_reflTransGen]
  refine ⟨yo.property, ?_⟩
  clear hconn
  induction hp with
  | refl => exact ⟨yo.property, EqvGen.refl _⟩
  | @tail z w hpath hstep ih =>
    obtain ⟨hz, hzc⟩ := ih
    have hwc : EqvGen (FrozenStep cellDist (F ∪ R)) y w := by
      rw [EqvGen.eqvGen_eq_reflTransGen]
      exact hpath.tail hstep
    have hw : w.val ∈ F := w.property.resolve_right (havoid w hwc)
    have hstep' : FrozenStep cellDist F ⟨z.val, hz⟩ ⟨w.val, hw⟩ := hstep
    exact ⟨hw, EqvGen.trans _ _ _ hzc (EqvGen.rel _ _ hstep')⟩

/-- Both the old-only and newly enlarged component branches satisfy
the size bound at the intermediate scale, when G is nonempty. -/
theorem card_connectedSubset_le_pow (F R : Set (CellIndex d))
    (S G : Finset (CellIndex d)) {D ρ : ℕ}
    (hd : 2 ≤ d) (hρ : 4 ≤ ρ) (hD : D ≤ ρ)
    (hG : G.card ≤ ρ ^ 16) (hdiam : ∀ x y : F,
      EqvGen (FrozenStep cellDist F) x y → cellDist x.val y.val ≤ D)
    (hR : ∀ z ∈ R, ∃ g ∈ G, cellDist g z ≤ 1 + ρ ^ 59)
    {y : (F ∪ R : Set (CellIndex d))}
    (hS : ∀ x ∈ S, ∃ hx : x ∈ F ∪ R,
      EqvGen (FrozenStep cellDist (F ∪ R)) y ⟨x, hx⟩) :
    S.card ≤ ρ ^ (70 * d) := by
  classical
  by_cases h : ∃ z : (F ∪ R : Set (CellIndex d)),
      EqvGen (FrozenStep cellDist (F ∪ R)) y z ∧ z.val ∈ R
  · obtain ⟨z, hconn, hz⟩ := h
    apply component_card_bound_of_cellBall_cover (G := G) (R := 1 + ρ ^ 59 + D + 2)
      hd (by omega) (by omega) (frozen_radius_lt_pow_sixty hρ hD) hG
    intro x hx
    obtain ⟨hx', hc⟩ := hS x hx
    obtain ⟨w, hw, hdist⟩ := exists_near_new_region_of_frozen_connected cellDist F R
      cellDist_self cellDist_comm cellDist_triangle hdiam
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ hc) hconn) hz
    obtain ⟨g, hg, hgw⟩ := hR w hw
    refine ⟨g, hg, (cellDist_triangle g w x).trans ?_⟩
    rw [cellDist_comm w x]
    change cellDist x w ≤ D + 2 at hdist
    omega
  · have ha : ∀ z : (F ∪ R : Set (CellIndex d)),
        EqvGen (FrozenStep cellDist (F ∪ R)) y z → z.val ∉ R :=
      fun z hz hr => h ⟨z, hz, hr⟩
    have hrad : D + 1 < ρ ^ 60 := by
      have := frozen_radius_lt_pow_sixty hρ hD
      omega
    apply component_card_bound_of_cellBall_cover (G := {y.val}) (R := D + 1)
      hd (by omega) (by omega) hrad
      (by simpa using (one_le_pow₀ (show 1 ≤ ρ by omega) : 1 ≤ ρ ^ 16))
    intro x hx
    obtain ⟨hx', hconn⟩ := hS x hx
    obtain ⟨hy, hxF, hc⟩ := connected_old_of_avoids_new ha hconn
    exact ⟨y.val, Finset.mem_singleton_self _, (hdiam ⟨y.val, hy⟩ ⟨x, hxF⟩ hc).trans (by omega)⟩

end QuantumPercolation.Finite
