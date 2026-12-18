import QuantumPercolation.Probability.ConditionalFreeze
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Project each distance-two frozen chain onto a chain of selected centers. -/

namespace QuantumPercolation

open Relation

variable {ι : Type*}

/-- The centers whose local exceptional-site count permits freezing. -/
def selectedCenters (dist : ι → ι → ℕ) (L B : ℕ) (bad : Set ι) : Set ι :=
  {x ∈ bad | (bad ∩ {z | dist x z ≤ L}).encard ≤ B}

/-- Distance-two adjacency, restricted to a prescribed frozen set. -/
def freezeStep (dist : ι → ι → ℕ) (F : Set ι) (x y : ι) : Prop :=
  x ∈ F ∧ y ∈ F ∧ dist x y ≤ 2

private def frozenCenterGraph (dist : ι → ι → ℕ) (centers : Set ι) (b : ℕ)
    (hsym : ∀ x y, dist x y = dist y x) : SimpleGraph ι where
  Adj x y := x ≠ y ∧ x ∈ centers ∧ y ∈ centers ∧ dist x y ≤ b
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.2.1, h.2.1, hsym x y ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem frozenCenterGraph.support_in_centers (dist : ι → ι → ℕ)
    (centers : Set ι) (b : ℕ) (hsym : ∀ x y, dist x y = dist y x) {x y : ι}
    (w : (frozenCenterGraph dist centers b hsym).Walk x y) (hx : x ∈ centers) :
    ∀ z ∈ w.support, z ∈ centers := by
  induction w with
  | nil =>
    intro z hz
    rcases List.mem_singleton.mp hz with rfl
    exact hx
  | cons h _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact ih h.2.2.1 z hz

/-- The frozen components of Section 4.3 have diameter at most `(B+2)b`, where
`b=2r+D+4` and D bounds the old component diameters. The strict
large-scale comparison with `L^(4/5)` is then numerical. -/
theorem nextFrozen_connected_dist_le (dist : ι → ι → ℕ) (L r B D : ℕ)
    (bad old : Set ι) (hdiag : ∀ x, dist x x = 0)
    (hsym : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hOld : ∀ x y, x ∈ old → y ∈ old → ReflTransGen (freezeStep dist old) x y → dist x y ≤ D)
    (hsize : B * (2 * r + D + 4) ≤ L)
    {x y : ι} (hx : x ∈ nextFrozen dist L r B bad old)
    (hpath : ReflTransGen (freezeStep dist (nextFrozen dist L r B bad old)) x y) :
    dist x y ≤ (B + 2) * (2 * r + D + 4) := by
  let b := 2 * r + D + 4
  let C := selectedCenters dist L B bad
  let G := frozenCenterGraph dist C b hsym
  let P := fun c z => dist c z ≤ r ∨
    ∃ u v, dist c u ≤ r ∧ dist u v ≤ 2 ∧ v ∈ old ∧ z ∈ old ∧
      ReflTransGen (freezeStep dist old) v z
  let I := fun z => (z ∈ old ∧ x ∈ old ∧ ReflTransGen (freezeStep dist old) x z) ∨
    ∃ a c, a ∈ C ∧ c ∈ C ∧ dist x a ≤ b ∧ G.Reachable a c ∧ P c z
  have hP (c z : ι) (h : P c z) : dist c z ≤ r + D + 2 := by
    rcases h with h | ⟨u, v, hcu, huv, hv, hz, conn⟩
    · omega
    · have h₁ := htri c u z
      have h₂ := htri u v z
      have h₃ := hOld v z hv hz conn
      omega
  have hlink {a c k : ι} (ha : G.Reachable a c) (hc : c ∈ C) (hk : k ∈ C)
      (h : dist c k ≤ b) : G.Reachable a k := by
    by_cases he : c = k
    · exact he ▸ ha
    · exact ha.trans (SimpleGraph.Adj.reachable (show G.Adj c k from ⟨he, hc, hk, h⟩))
  have hI : I y := by
    induction hpath with
    | refl =>
      rcases hx with hxold | ⟨a, ha, hac, hax⟩
      · exact Or.inl ⟨hxold, hxold, .refl⟩
      · have hxa := (hsym x a).le.trans hax
        exact Or.inr ⟨a, a, ⟨ha, hac⟩, ⟨ha, hac⟩, by dsimp [b]; omega,
          SimpleGraph.Reachable.refl _, Or.inl hax⟩
    | @tail z w _ hzw ih =>
      obtain ⟨_, hw, hzw⟩ := hzw
      rcases ih with ⟨hz, hxo, hxz⟩ | ⟨a, c, ha, hc, hxa, hconn, hlast⟩
      · rcases hw with hwo | ⟨k, hk, hkc, hkw⟩
        · exact Or.inl ⟨hwo, hxo, hxz.tail ⟨hz, hwo, hzw⟩⟩
        · have h₁ := hOld x z hxo hz hxz
          have h₂ := htri x z k
          have h₃ := htri z w k
          have h₄ := (hsym w k).le.trans hkw
          exact Or.inr ⟨k, k, ⟨hk, hkc⟩, ⟨hk, hkc⟩, by dsimp [b]; omega,
            SimpleGraph.Reachable.refl _, Or.inl hkw⟩
      · rcases hw with hwo | ⟨k, hk, hkc, hkw⟩
        · refine Or.inr ⟨a, c, ha, hc, hxa, hconn, ?_⟩
          rcases hlast with h | ⟨u, v, hcu, huv, hv, hz, conn⟩
          · exact Or.inr ⟨z, w, h, hzw, hwo, hwo, .refl⟩
          · exact Or.inr ⟨u, v, hcu, huv, hv, hwo, conn.tail ⟨hz, hwo, hzw⟩⟩
        · have h₁ := hP c z hlast
          have h₂ := htri c z k
          have h₃ := htri z w k
          have h₄ := (hsym w k).le.trans hkw
          exact Or.inr ⟨a, k, ha, ⟨hk, hkc⟩, hxa,
            hlink hconn hc ⟨hk, hkc⟩ (by dsimp [b]; omega), Or.inl hkw⟩
  rcases hI with ⟨hy, hxo, hconn⟩ | ⟨a, c, ha, _, hxa, hconn, hlast⟩
  · have h := hOld x y hxo hy hconn
    rw [Nat.add_mul, two_mul]
    omega
  · obtain ⟨chain⟩ := hconn
    apply frozen_chain_end_dist_le (G := G) dist hdiag htri (fun _ _ h => h.2.2.2) hsize chain
      (fun z hz => (frozenCenterGraph.support_in_centers dist C b hsym chain ha z hz).1)
      ha.2 hxa
    have h := hP c y hlast
    change dist c y ≤ 2 * r + D + 4
    omega

end QuantumPercolation
