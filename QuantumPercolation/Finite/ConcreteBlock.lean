import QuantumPercolation.Finite.FrozenBlock

/-! The geometric components label the actual occupied star matrices. -/

namespace QuantumPercolation.Finite

open Relation

variable {d : ℕ}

/-- Each occupied block in the intermediate frozen set (F^0) has
the cardinal bound in the proof of Lemma 6.1, including components away from the new
region. -/
theorem card_occupiedFrozenBlock_le_pow (Q : Finset (OddSite d))
    (F R : Set (CellIndex d)) (G : Finset (CellIndex d)) {D ρ : ℕ}
    (hd : 2 ≤ d) (hρ : 4 ≤ ρ) (hD : D ≤ ρ)
    (hG : G.card ≤ ρ ^ 16) (hdiam : ∀ x y : F,
      EqvGen (FrozenStep cellDist F) x y → cellDist x.val y.val ≤ D)
    (hR : ∀ z ∈ R, ∃ g ∈ G, cellDist g z ≤ 1 + ρ ^ 59)
    (O : Set Q) (hO : ∀ i ∈ O, (cellEquiv d).symm i.val ∈ F ∪ R)
    (c : Option (FrozenComponent cellDist (F ∪ R))) :
    Nat.card (OccupiedBlock O (fun i : Q => frozenLabel cellDist (F ∪ R)
      ((cellEquiv d).symm i.val)) c) ≤ ρ ^ (70 * d) := by
  classical
  let label := fun i : Q => frozenLabel cellDist (F ∪ R) ((cellEquiv d).symm i.val)
  let J := OccupiedBlock O label c
  change Nat.card J ≤ _
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rw [Nat.card_eq_zero.mpr (Or.inl hJ)]
    exact Nat.zero_le _
  obtain ⟨y⟩ := hJ
  let emb : J ↪ CellIndex d := ⟨fun i => (cellEquiv d).symm i.val.val,
    fun _ _ h => Subtype.ext (Subtype.ext ((cellEquiv d).symm.injective h))⟩
  let S := Finset.univ.map emb
  let yo : (F ∪ R : Set (CellIndex d)) := ⟨emb y, hO y.val y.property.1⟩
  have hcard : S.card = Nat.card J := by
    simp [S, Nat.card_eq_fintype_card]
  rw [← hcard]
  apply card_connectedSubset_le_pow F R S G hd hρ hD hG hdiam hR (y := yo)
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
  have hiF : (cellEquiv d).symm i.val.val ∈ F ∪ R := hO i.val i.property.1
  have hyF : (cellEquiv d).symm y.val.val ∈ F ∪ R := hO y.val y.property.1
  have hlabel := y.property.2.trans i.property.2.symm
  change frozenLabel cellDist (F ∪ R) ((cellEquiv d).symm y.val.val) =
    frozenLabel cellDist (F ∪ R) ((cellEquiv d).symm i.val.val) at hlabel
  simp only [frozenLabel, dif_pos hyF, dif_pos hiF, Option.some.injEq] at hlabel
  subst x
  exact ⟨hiF, Quotient.exact hlabel⟩

end QuantumPercolation.Finite
