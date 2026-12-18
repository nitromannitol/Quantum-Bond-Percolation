import QuantumPercolation.CellBoxes
import QuantumPercolation.Finite.CommonGeometry

/-! Cardinality estimates for frozen components in cell coordinates. -/

namespace QuantumPercolation.Finite

open Relation
variable {d : ℕ}

/-- A set covered by radius-R balls about the exceptional sites has
cardinality bounded by the number of centers times the cell ball size. -/
theorem card_le_card_mul_cellBall {S G : Finset (CellIndex d)} {R : ℕ}
    (hd : 0 < d) (hR : 1 ≤ R)
    (hcover : ∀ x ∈ S, ∃ g ∈ G, cellDist g x ≤ R) :
    S.card ≤ G.card * (2 ^ (d - 1) * (2 * R + 1) ^ d) := by
  classical
  calc
    S.card ≤ (G.biUnion fun g => cellBall g R).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨g, hg, hdist⟩ := hcover x hx
      exact Finset.mem_biUnion.mpr ⟨g, hg, (mem_cellBall hR).mpr hdist⟩
    _ ≤ ∑ g ∈ G, (cellBall g R).card := Finset.card_biUnion_le
    _ = _ := by simp [card_cellBall _ _ hd hR]

/-- If the frozen component meets the new region, its sites are covered
by enlarged balls about the exceptional sites. The enlargement is the
old diameter plus one distance-two step. -/
theorem card_component_le_of_meets_new_region
    (F R : Set (CellIndex d)) (S G : Finset (CellIndex d)) {b D : ℕ}
    (hd : 0 < d) (hRad : 1 ≤ b + D + 2)
    (hdiam : ∀ x y : F, EqvGen (FrozenStep cellDist F) x y → cellDist x.val y.val ≤ D)
    {y : (F ∪ R : Set (CellIndex d))} (hy : y.val ∈ R)
    (hS : ∀ x ∈ S, ∃ hx : x ∈ F ∪ R, EqvGen (FrozenStep cellDist (F ∪ R)) ⟨x, hx⟩ y)
    (hR : ∀ z ∈ R, ∃ g ∈ G, cellDist g z ≤ b) :
    S.card ≤ G.card * (2 ^ (d - 1) * (2 * (b + D + 2) + 1) ^ d) := by
  apply card_le_card_mul_cellBall hd hRad
  intro x hx
  obtain ⟨hx', hc⟩ := hS x hx
  obtain ⟨z, hz, hdist⟩ := exists_near_new_region_of_frozen_connected cellDist F R
    cellDist_self cellDist_comm cellDist_triangle hdiam hc hy
  obtain ⟨g, hg, hgz⟩ := hR z hz
  refine ⟨g, hg, (cellDist_triangle g z x).trans ?_⟩
  rw [cellDist_comm z x]
  change cellDist x z ≤ D + 2 at hdist
  omega

/-- The scale arithmetic for the large components in the proof of Lemma 6.1, with the
exact lattice label count. -/
theorem component_card_bound_of_cellBall_cover {S G : Finset (CellIndex d)} {R ρ : ℕ}
    (hd : 2 ≤ d) (hρ : 3 ≤ ρ) (hR : 1 ≤ R) (hlarge : R < ρ ^ 60)
    (hG : G.card ≤ ρ ^ 16)
    (hcover : ∀ x ∈ S, ∃ g ∈ G, cellDist g x ≤ R) :
    S.card ≤ ρ ^ (70 * d) := by
  have hlabels : 2 ^ (d - 1) ≤ ρ ^ d :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hside : 2 * R + 1 ≤ ρ ^ 61 := by
    rw [show (61 : ℕ) = 60 + 1 by decide, pow_succ]
    have hmul := Nat.mul_le_mul_left (ρ ^ 60) hρ
    omega
  calc
    _ ≤ G.card * (2 ^ (d - 1) * (2 * R + 1) ^ d) :=
      card_le_card_mul_cellBall (by omega) hR hcover
    _ ≤ ρ ^ 16 * (ρ ^ d * (ρ ^ 61) ^ d) :=
      Nat.mul_le_mul hG (Nat.mul_le_mul hlabels (Nat.pow_le_pow_left hside _))
    _ = ρ ^ (16 + 62 * d) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end QuantumPercolation.Finite
