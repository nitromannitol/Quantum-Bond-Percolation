import QuantumPercolation.Probability.ConditionalBoxTest
import QuantumPercolation.Finite.CommonGeometry

/-! The actual intermediate and enlarged frozen records in the
parent box, using the same occupied/free sets as the probability law. -/

namespace QuantumPercolation.Finite

open Relation

variable {d : ℕ}

/-- Freeze the old set together with the region actually exposed by
the intermediate count test. Intersecting with a parent is done by
testOccupied and testFree. -/
def parentIntermediateFrozen (F : Set (CellIndex d)) (G : Finset (CellIndex d)) (ρ : ℕ) :
    Set (CellIndex d) :=
  F ∪ {x | ∃ g ∈ G, cellDist g x < 1 + ρ ^ 59}

/-- The exceptional columns of the actual odd-cell box. -/
noncomputable def parentExceptionalColumns (C G : Finset (CellIndex d)) :
    Finset (oddCellSet C) := by
  classical
  exact Finset.univ.filter fun i => (cellEquiv d).symm i.val ∈ G

theorem mem_parentExceptionalColumns (C G : Finset (CellIndex d)) (i : oddCellSet C) :
    i ∈ parentExceptionalColumns C G ↔ (cellEquiv d).symm i.val ∈ G := by
  simp [parentExceptionalColumns]

theorem card_parentExceptionalColumns {C G : Finset (CellIndex d)} (hGC : G ⊆ C) :
    (parentExceptionalColumns C G).card = G.card := by
  classical
  let e : oddCellSet C ↪ CellIndex d :=
    ⟨fun i => (cellEquiv d).symm i.val, fun _ _ h => Subtype.ext ((cellEquiv d).symm.injective h)⟩
  have he : (parentExceptionalColumns C G).map e = G := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (mem_parentExceptionalColumns C G i).mp hi
    · intro hx
      let i := oddCellEquiv C ⟨x, hGC hx⟩
      have hi : e i = x := (cellEquiv d).symm_apply_apply x
      exact Finset.mem_map.mpr ⟨i, (mem_parentExceptionalColumns C G i).mpr (hi.symm ▸ hx), hi⟩
  calc
    _ = ((parentExceptionalColumns C G).map e).card := (Finset.card_map e).symm
    _ = _ := congrArg Finset.card he

/-- Enlarging the frozen record enlarges the occupied common space
and reduces the free set. -/
theorem test_sets_nested (C : Finset (CellIndex d)) {F F' : Set (CellIndex d)}
    (hFF : F ⊆ F') (sample : CellIndex d → Bool) :
    testOccupied C F sample ⊆ testOccupied C F' sample ∧
      testFree C F' ⊆ testFree C F ∧
      testOccupied C F' sample \ testOccupied C F sample ⊆ testFree C F := by
  refine ⟨fun i hi => ⟨hFF hi.1, hi.2⟩, fun i hi h => hi (hFF h), ?_⟩
  rintro i ⟨hi, hnot⟩ h
  exact hnot ⟨h, hi.2⟩

theorem testOccupied_disjoint_testFree (C : Finset (CellIndex d)) (F : Set (CellIndex d))
    (sample : CellIndex d → Bool) : Disjoint (testOccupied C F sample) (testFree C F) :=
  Set.disjoint_left.mpr fun _ hi hj => hj hi.1

/-- A completion of the enlarged frozen record is automatically
a completion of each intermediate subrecord of the same sample. -/
theorem test_compatible_of_subset (C : Finset (CellIndex d)) {F F' : Set (CellIndex d)}
    (hFF : F ⊆ F') (sample : CellIndex d → Bool) (a : oddCellSet C → ℝ)
    (hO : ∀ i ∈ testOccupied C F' sample, a i = 1)
    (hA : ∀ i ∉ testOccupied C F' sample, i ∉ testFree C F' → a i = 0) :
    (∀ i ∈ testOccupied C F sample, a i = 1) ∧
      (∀ i ∉ testOccupied C F sample, i ∉ testFree C F → a i = 0) := by
  refine ⟨fun i hi => hO i ((test_sets_nested C hFF sample).1 hi), ?_⟩
  intro i hi hj
  have hf : (cellEquiv d).symm i.val ∈ F := by
    by_contra hn
    exact hj hn
  apply hA i
  · intro h
    exact hi ⟨hf, h.2⟩
  · exact fun h => h (hFF hf)

/-- Transport a frozen path of the odd-column subtype to the
corresponding global frozen path. -/
theorem parent_frozenLabel_diameter (C : Finset (CellIndex d)) (F : Set (CellIndex d)) {D : ℕ}
    (hdiam : ∀ x y : F, EqvGen (FrozenStep cellDist F) x y → cellDist x.val y.val ≤ D) :
    let dist := fun i j : oddCellSet C => oddDistance i.val j.val
    let FQ := {i : oddCellSet C | (cellEquiv d).symm i.val ∈ F}
    ∀ i ∈ FQ, ∀ j ∈ FQ, frozenLabel dist FQ i = frozenLabel dist FQ j → dist i j ≤ D := by
  classical
  dsimp only
  let dist := fun i j : oddCellSet C => oddDistance i.val j.val
  let FQ := {i : oddCellSet C | (cellEquiv d).symm i.val ∈ F}
  let f : FQ → F := fun i => ⟨(cellEquiv d).symm i.val.val, i.property⟩
  intro i hi j hj hlabel
  change i ∈ FQ at hi
  change j ∈ FQ at hj
  change frozenLabel dist FQ i = frozenLabel dist FQ j at hlabel
  simp only [frozenLabel, dif_pos hi, dif_pos hj, Option.some.injEq] at hlabel
  have hc : EqvGen (FrozenStep dist FQ) ⟨i, hi⟩ ⟨j, hj⟩ := Quotient.exact hlabel
  have hmap : ∀ x y : FQ, EqvGen (FrozenStep dist FQ) x y →
      EqvGen (FrozenStep cellDist F) (f x) (f y) := by
    intro x y hc
    induction hc with
    | rel x y h => exact EqvGen.rel _ _ h
    | refl x => exact EqvGen.refl _
    | symm x y _ ih => exact EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂
  exact hdiam (f ⟨i, hi⟩) (f ⟨j, hj⟩) (hmap _ _ hc)

end QuantumPercolation.Finite
