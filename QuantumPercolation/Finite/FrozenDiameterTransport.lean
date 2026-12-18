import QuantumPercolation.Finite.ParentTestSets
import QuantumPercolation.Probability.ConditionalFreezeDiameter

/-! Transport the actual freezing-chain diameter guarantee to the
subtype relation used by the finite common-space decomposition. -/

namespace QuantumPercolation.Finite

open Relation

variable {ι : Type} {dist : ι → ι → ℕ} {F : Set ι}

/-- The subtype equivalence closure of distance-two adjacency gives
a path of freezing steps in the ambient lattice. -/
theorem frozen_eqvGen_to_freezeStep
    (hsymm : ∀ i j, dist i j = dist j i)
    {x y : F} (h : EqvGen (FrozenStep dist F) x y) :
    ReflTransGen (freezeStep dist F) x.val y.val := by
  letI : Std.Symm (FrozenStep dist F) := ⟨fun i j hij => by
    change dist j.val i.val ≤ 2
    rwa [hsymm j.val i.val]⟩
  rw [EqvGen.eqvGen_eq_reflTransGen] at h
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail z w _ hstep ih => exact ih.tail ⟨z.property, w.property, hstep⟩

/-- Apply an ambient frozen-component diameter theorem to the
finite common-space component relation. -/
theorem frozen_diameter_of_freezeStep
    (hsymm : ∀ i j, dist i j = dist j i) {D : ℕ}
    (hdiam : ∀ i j, i ∈ F → j ∈ F → ReflTransGen (freezeStep dist F) i j → dist i j ≤ D) :
    ∀ x y : F, EqvGen (FrozenStep dist F) x y → dist x.val y.val ≤ D :=
  fun x y hc => hdiam x.val y.val x.property y.property (frozen_eqvGen_to_freezeStep hsymm hc)

end QuantumPercolation.Finite
