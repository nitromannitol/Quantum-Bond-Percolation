import QuantumPercolation.Finite.CommonBlocks

/-! Geometric freezing facts for a finite range-one matrix. -/

namespace QuantumPercolation.Finite

open Matrix Relation

variable {o : Type*}

/-- Two frozen sites are adjacent for the purposes of the common-space
decomposition if their distance is at most two. -/
def FrozenStep (dist : o → o → ℕ) (F : Set o) (x y : F) : Prop :=
  dist x.val y.val ≤ 2

/-- The equivalence closure of the distance-two adjacency. -/
def FrozenComponent (dist : o → o → ℕ) (F : Set o) :=
  Quotient (EqvGen.setoid (FrozenStep dist F))

/-- Sites outside the frozen set have no frozen-component label. -/
noncomputable def frozenLabel (dist : o → o → ℕ) (F : Set o) (x : o) :
    Option (FrozenComponent dist F) := by
  classical
  exact if hx : x ∈ F then some (Quotient.mk _ ⟨x, hx⟩) else none

theorem frozenLabel_eq_of_dist_le_two {dist : o → o → ℕ} {F : Set o} {x y : o}
    (hx : x ∈ F) (hy : y ∈ F) (h : dist x y ≤ 2) :
    frozenLabel dist F x = frozenLabel dist F y := by
  classical
  simp only [frozenLabel, dif_pos hx, dif_pos hy, Option.some.injEq]
  exact Quotient.sound (EqvGen.rel _ _ h)

variable [Fintype o] [DecidableEq o]

/-- Range one suffices for the distance-two components of the frozen set
to separate both the occupied block and all free row constraints. -/
theorem commonSpace_eq_iSup_frozenComponents (K : Matrix o o ℝ) (dist : o → o → ℕ)
    (F O A : Set o) (hO : O ⊆ F) (hsymm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hrange : ∀ i j, K i j ≠ 0 → dist i j ≤ 1) :
    commonSpace K O A =
      ⨆ b, commonSpace K (O ∩ {i | frozenLabel dist F i = b}) A := by
  classical
  letI : Finite (FrozenComponent dist F) := inferInstanceAs (Finite (Quotient _))
  letI : Fintype (Option (FrozenComponent dist F)) := Fintype.ofFinite _
  apply commonSpace_eq_iSup_labels
  · intro i hi j hj hne
    exact frozenLabel_eq_of_dist_le_two (hO hi) (hO hj) ((hrange i j hne).trans (by decide))
  · intro i _ j hj k hk hij hik
    have hji : dist j i ≤ 1 := (hsymm j i).le.trans (hrange i j hij)
    exact frozenLabel_eq_of_dist_le_two (hO hj) (hO hk)
      ((htri j i k).trans (Nat.add_le_add hji (hrange i k hik)))

omit [Fintype o] [DecidableEq o] in
/-- A component of the union that meets the newly frozen region lies
within one old component diameter plus one step of that region. The
region can have several connected components. -/
theorem exists_near_new_region_of_frozen_connected
    (dist : o → o → ℕ) (F R : Set o) {D : ℕ}
    (hself : ∀ x, dist x x = 0)
    (hsymm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hdiam : ∀ x y : F, EqvGen (FrozenStep dist F) x y → dist x.val y.val ≤ D)
    {x y : (F ∪ R : Set o)} (hconn : EqvGen (FrozenStep dist (F ∪ R)) x y)
    (hy : y.val ∈ R) : ∃ z ∈ R, dist x.val z ≤ D + 2 := by
  by_cases hx : x.val ∈ R
  · exact ⟨x.val, hx, by simp [hself]⟩
  let xo : F := ⟨x.val, x.property.resolve_right hx⟩
  letI : Std.Symm (FrozenStep dist (F ∪ R)) := ⟨fun x y h => by
    change dist y.val x.val ≤ 2
    rwa [hsymm y.val x.val]⟩
  have hpath : ReflTransGen (FrozenStep dist (F ∪ R)) x y := by
    rwa [← EqvGen.eqvGen_eq_reflTransGen]
  have hprefix :
      (∃ z ∈ R, dist x.val z ≤ D + 2) ∨
        (∃ hy' : y.val ∈ F, EqvGen (FrozenStep dist F) xo ⟨y.val, hy'⟩) := by
    clear hy hconn
    induction hpath with
    | refl => exact Or.inr ⟨xo.property, EqvGen.refl _⟩
    | @tail z w _ hstep ih =>
      rcases ih with hd | ⟨hz, hzconn⟩
      · exact Or.inl hd
      · by_cases hw : w.val ∈ R
        · exact Or.inl ⟨w.val, hw,
            (htri x.val z.val w.val).trans (Nat.add_le_add (hdiam _ _ hzconn) hstep)⟩
        · let zo : F := ⟨z.val, hz⟩
          let wo : F := ⟨w.val, w.property.resolve_right hw⟩
          have hzw : FrozenStep dist F zo wo := hstep
          exact Or.inr ⟨wo.property, EqvGen.trans _ _ _ hzconn (EqvGen.rel zo wo hzw)⟩
  rcases hprefix with he | ⟨hy', hc⟩
  · exact he
  · exact ⟨y.val, hy, (hdiam _ _ hc).trans (by omega)⟩

end QuantumPercolation.Finite
