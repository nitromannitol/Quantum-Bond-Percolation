import QuantumPercolation.Finite.BinaryBlocks
import QuantumPercolation.Finite.CommonGeometry

/-! Adding one column joins at most one occupied component under the
range-one condition. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Classical

variable {o c : Type*} [Fintype o] [DecidableEq o]

/-- Inserting one occupied site raises the maximum block size by at
most one when the site couples to only one old block. -/
theorem exists_singleSite_blockPartition (K : Matrix o o ℝ) (hK : K.IsSymm)
    (O : Set o) (label : o → c) (default : c) {i : o} (hi : i ∉ O) {N : ℕ}
    (hblock : ∀ x ∈ O, ∀ y ∈ O, K x y ≠ 0 → label x = label y)
    (hjoin : ∀ x ∈ O, ∀ y ∈ O, K i x ≠ 0 → K i y ≠ 0 → label x = label y)
    (hsize : ∀ b, Nat.card (OccupiedBlock O label b) ≤ N) :
    ∃ label' : o → c,
      (∀ x ∈ insert i O, ∀ y ∈ insert i O, K x y ≠ 0 → label' x = label' y) ∧
      (∀ b, Nat.card (OccupiedBlock (insert i O) label' b) ≤ N + 1) := by
  let bnew := if h : ∃ x ∈ O, K i x ≠ 0 then label (Classical.choose h) else default
  let label' := Function.update label i bnew
  have hb (x : o) (hx : x ∈ O) (hk : K i x ≠ 0) : bnew = label x := by
    rw [show bnew = label (Classical.choose (show ∃ x ∈ O, K i x ≠ 0 from ⟨x, hx, hk⟩)) by
      dsimp [bnew]
      rw [dif_pos ⟨x, hx, hk⟩]]
    exact hjoin _ (Classical.choose_spec (show ∃ x ∈ O, K i x ≠ 0 from ⟨x, hx, hk⟩)).1
      x hx (Classical.choose_spec (show ∃ x ∈ O, K i x ≠ 0 from ⟨x, hx, hk⟩)).2 hk
  have hp (x : o) (hx : x ≠ i) : label' x = label x := Function.update_of_ne hx _ _
  refine ⟨label', ?_, ?_⟩
  · intro x hx y hy hn
    rcases Set.mem_insert_iff.mp hx with hxi | hx
    · subst x
      rcases Set.mem_insert_iff.mp hy with hyi | hy
      · subst y
        rfl
      · rw [show label' i = bnew from Function.update_self _ _ _, hp y (fun h => hi (h ▸ hy))]
        exact hb y hy hn
    · rcases Set.mem_insert_iff.mp hy with hyi | hy
      · subst y
        rw [hp x (fun h => hi (h ▸ hx)), show label' i = bnew from Function.update_self _ _ _]
        apply (hb x hx _).symm
        exact fun h => hn ((congrFun (congrFun hK i) x).trans h)
      · rw [hp x (fun h => hi (h ▸ hx)), hp y (fun h => hi (h ▸ hy))]
        exact hblock x hx y hy hn
  · intro b
    let f : OccupiedBlock (insert i O) label' b → Option (OccupiedBlock O label b) :=
      fun x => if hx : x.val = i then none else some ⟨x.val,
        (Set.mem_insert_iff.mp x.property.1).resolve_left hx, (hp x.val hx).symm.trans x.property.2⟩
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      by_cases hx : x.val = i <;> by_cases hy : y.val = i
      · exact hx.trans hy.symm
      · simp [f, hx, hy] at h
      · simp [f, hx, hy] at h
      · simpa [f, hx, hy] using congrArg (Option.map (fun z : OccupiedBlock O label b => z.val)) h
    rw [Nat.card_eq_fintype_card]
    have hsize' : Fintype.card (OccupiedBlock O label b) ≤ N := by
      simpa only [← Nat.card_eq_fintype_card] using hsize b
    exact (Fintype.card_le_of_injective f hf).trans (Fintype.card_option.trans_le
      (Nat.add_le_add_right hsize' 1))

omit [Fintype o] [DecidableEq o] in
/-- For range-one couplings, any two occupied neighbors of the added
site are in the same frozen distance-two component. -/
theorem frozenLabels_agree_of_coupled_to_same_site {dist : o → o → ℕ} {F : Set o}
    (hsymm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {i x y : o} (hx : x ∈ F) (hy : y ∈ F)
    (hix : dist i x ≤ 1) (hiy : dist i y ≤ 1) :
    frozenLabel dist F x = frozenLabel dist F y := by
  apply frozenLabel_eq_of_dist_le_two hx hy
  exact (htri x i y).trans (Nat.add_le_add ((hsymm x i).le.trans hix) hiy)

end QuantumPercolation.Finite
