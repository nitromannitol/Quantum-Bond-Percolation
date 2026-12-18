import QuantumPercolation.Finite.CubePrescription

/-! Connected boundary layer of an integer coordinate cube. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d r : ℕ}

/-- The inner boundary of the centered closed cube. -/
def largeCubeBoundary (c : Site d) (r : ℕ) : Set (Site d) :=
  {x | x ∈ largeCubeFinset c r ∧ ∃ i, x i = c i - (r : ℤ) ∨ x i = c i + (r : ℤ)}

theorem largeCubeBoundary_mem (c : Site d) (r : ℕ) {x : Site d}
    (hx : x ∈ largeCubeBoundary c r) : x ∈ largeCubeFinset c r := hx.1

/-- An internal vertex touching an exterior neighbor lies in the
inner boundary. -/
theorem largeCubeBoundary_of_exit (c : Site d) {x y : Site d}
    (hx : x ∈ largeCubeFinset c r) (hy : y ∉ largeCubeFinset c r)
    (hadj : (lattice d).Adj x y) : x ∈ largeCubeBoundary c r := by
  refine ⟨hx, ?_⟩
  have hbounds := (mem_largeCubeFinset c r x).mp hx
  obtain ⟨i, h | h⟩ := hadj
  · refine ⟨i, Or.inr ?_⟩
    by_contra hne
    apply hy
    rw [h, mem_largeCubeFinset]
    intro j
    have hb := hbounds j
    by_cases hji : j = i
    · subst j
      simp [unit]
      omega
    · simp [unit, hji]
      omega
  · refine ⟨i, Or.inl ?_⟩
    by_contra hne
    apply hy
    have he : y = x - unit i := by rw [h, add_sub_cancel_right]
    rw [he, mem_largeCubeFinset]
    intro j
    have hb := hbounds j
    by_cases hji : j = i
    · subst j
      simp [unit]
      omega
    · simp [unit, hji]
      omega

/-- Moving one coordinate by one is a lattice edge. -/
theorem lattice_adj_update_succ (x : Site d) (i : Fin d) (a : ℤ) :
    (lattice d).Adj (Function.update x i a) (Function.update x i (a+1)) := by
  refine ⟨i, Or.inl ?_⟩
  funext j
  by_cases h : j = i <;> simp [Function.update, unit, h]

/-- A coordinate segment with every internal edge open is a graph
path. This works in either direction and at negative coordinates. -/
theorem coordinate_segment_reachable (G : SimpleGraph (Site d)) (x : Site d)
    (i : Fin d) (a b : ℤ)
    (hstep : ∀ t : ℤ, min a b ≤ t → t < max a b →
      G.Adj (Function.update x i t) (Function.update x i (t+1))) :
    G.Reachable (Function.update x i a) (Function.update x i b) := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (fun t ht₁ ht₂ => hstep t (by simpa [min_comm] using ht₁)
      (by simpa [max_comm] using ht₂)) (by omega)).symm
  have hp (k : ℕ) (hk : k ≤ (b-a).toNat) :
      G.Reachable (Function.update x i a) (Function.update x i (a+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := hstep (a+(k : ℤ)) (by rw [min_eq_left hab]; omega)
        (by rw [max_eq_right hab]; omega)
      have hr := (ih (by omega)).trans he.reachable
      simpa [Int.natCast_succ, add_assoc] using hr
  have he : a + ((b-a).toNat : ℤ) = b := by omega
  simpa only [he] using hp (b-a).toNat le_rfl

theorem update_mem_largeCube (c : Site d) {x : Site d}
    (hx : x ∈ largeCubeFinset c r) (i : Fin d) {t : ℤ}
    (ht : c i - (r : ℤ) ≤ t ∧ t ≤ c i + (r : ℤ)) :
    Function.update x i t ∈ largeCubeFinset c r := by
  rw [mem_largeCubeFinset] at hx ⊢
  intro j
  by_cases h : j = i
  · subst j
    simpa using ht
  · simpa [Function.update_of_ne h] using hx j

/-- Updating a coordinate other than a fixed boundary coordinate
stays on its face throughout the cube. -/
theorem update_mem_largeCubeBoundary (c : Site d) {x : Site d}
    (hx : x ∈ largeCubeFinset c r) {i k : Fin d} (hik : i ≠ k)
    (hface : x k = c k - (r : ℤ) ∨ x k = c k + (r : ℤ)) {t : ℤ}
    (ht : c i - (r : ℤ) ≤ t ∧ t ≤ c i + (r : ℤ)) :
    Function.update x i t ∈ largeCubeBoundary c r :=
  ⟨update_mem_largeCube c hx i ht, k, by simpa [Function.update_of_ne hik.symm] using hface⟩

/-- Any coordinate change along a fixed face can be accomplished by
a sequence of boundary edges. -/
theorem boundary_update_reachable (G : SimpleGraph (Site d)) (c : Site d)
    (hopen : ∀ x ∈ largeCubeBoundary c r, ∀ y ∈ largeCubeBoundary c r,
      (lattice d).Adj x y → G.Adj x y)
    {x : Site d} (hx : x ∈ largeCubeFinset c r) {i k : Fin d} (hik : i ≠ k)
    (hface : x k = c k - (r : ℤ) ∨ x k = c k + (r : ℤ)) {t : ℤ}
    (ht : c i - (r : ℤ) ≤ t ∧ t ≤ c i + (r : ℤ)) :
    G.Reachable x (Function.update x i t) := by
  have hxi := (mem_largeCubeFinset c r x).mp hx i
  have hseg := coordinate_segment_reachable G x i (x i) t (fun a ha hb => by
    have hal : c i - (r : ℤ) ≤ a := (le_min hxi.1 ht.1).trans ha
    have hau : a+1 ≤ c i + (r : ℤ) := by
      have hm := (max_le hxi.2 ht.2)
      omega
    exact hopen _ (update_mem_largeCubeBoundary c hx hik hface ⟨hal,by omega⟩)
      _ (update_mem_largeCubeBoundary c hx hik hface ⟨by omega,hau⟩)
      (lattice_adj_update_succ x i a))
  simpa using hseg

/-- Any two points in the same face are joined by a boundary path.
Coordinate changes successively remove all mismatches. -/
theorem boundary_face_reachable (G : SimpleGraph (Site d)) (c : Site d)
    (hopen : ∀ x ∈ largeCubeBoundary c r, ∀ y ∈ largeCubeBoundary c r,
      (lattice d).Adj x y → G.Adj x y)
    {x y : Site d} (hx : x ∈ largeCubeFinset c r) (hy : y ∈ largeCubeFinset c r)
    (k : Fin d) (hface : y k = c k - (r : ℤ) ∨ y k = c k + (r : ℤ))
    (hxy : x k = y k) : G.Reachable x y := by
  classical
  let mismatch (z : Site d) := (Finset.univ : Finset (Fin d)).filter fun i => z i ≠ y i
  have haux (n : ℕ) : ∀ z : Site d, (mismatch z).card = n →
      z ∈ largeCubeFinset c r → z k = y k → G.Reachable z y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hn hz hzk
      by_cases hz' : z = y
      · subst z
        exact SimpleGraph.Reachable.refl _
      · have hne : ∃ i, z i ≠ y i := by
          by_contra! h
          exact hz' (funext h)
        obtain ⟨i, hi⟩ := hne
        have hik : i ≠ k := fun h => hi (h ▸ hzk)
        let w := Function.update z i (y i)
        have hyi := (mem_largeCubeFinset c r y).mp hy i
        have hzw : G.Reachable z w := boundary_update_reachable G c hopen hz hik
          (hzk.symm ▸ hface) hyi
        have hw : w ∈ largeCubeFinset c r := update_mem_largeCube c hz i hyi
        have hwk : w k = y k := by simp [w, Function.update_of_ne hik.symm, hzk]
        have hmis : mismatch w = (mismatch z).erase i := by
          ext j
          by_cases hji : j = i
          · subst j
            simp [mismatch, w]
          · simp [mismatch, w, hji]
        have hdrop : (mismatch w).card < n := by
          rw [← hn, hmis]
          exact Finset.card_erase_lt_of_mem (by simp [mismatch, hi])
        exact hzw.trans (ih _ hdrop w rfl hw hwk)
  exact haux _ x rfl hx hxy

/-- The anchor of the lower face in coordinate j. -/
def boundaryAnchor (c : Site d) (r : ℕ) (j : Fin d) : Site d :=
  Function.update c j (c j - (r : ℤ))

theorem boundaryAnchor_mem (c : Site d) (r : ℕ) (j : Fin d) :
    boundaryAnchor c r j ∈ largeCubeBoundary c r := by
  refine ⟨update_mem_largeCube c (center_mem_largeCubeFinset c r) j ⟨le_rfl, by omega⟩,
    j, Or.inl (Function.update_self _ _ _)⟩

/-- In dimension at least two, the entire boundary is connected to
the lower-face anchor. If the current boundary coordinate is the
anchor axis, a second coordinate provides an intermediate face. -/
theorem boundary_reachable_anchor (G : SimpleGraph (Site d)) (c : Site d)
    (hd : 2 ≤ d)
    (hopen : ∀ x ∈ largeCubeBoundary c r, ∀ y ∈ largeCubeBoundary c r,
      (lattice d).Adj x y → G.Adj x y)
    (j : Fin d) {x : Site d} (hx : x ∈ largeCubeBoundary c r) :
    G.Reachable x (boundaryAnchor c r j) := by
  have hanchor := boundaryAnchor_mem c r j
  have hanchorj : boundaryAnchor c r j j = c j - (r : ℤ) := Function.update_self _ _ _
  have htarget : c j - (r : ℤ) ≤ c j - (r : ℤ) ∧ c j - (r : ℤ) ≤ c j + (r : ℤ) :=
    ⟨le_rfl, by omega⟩
  have hfinish (y : Site d) (hy : y ∈ largeCubeFinset c r) (hyj : y j = c j - (r : ℤ)) :
      G.Reachable y (boundaryAnchor c r j) :=
    boundary_face_reachable G c hopen hy hanchor.1 j (Or.inl hanchorj) (hyj.trans hanchorj.symm)
  obtain ⟨hxbox,i,hface⟩ := hx
  by_cases hij : i = j
  · subst i
    rcases hface with hl | hu
    · exact hfinish x hxbox hl
    · let k : Fin d := ⟨if j.val = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hkj : k ≠ j := by
        intro he
        have hv := congrArg Fin.val he
        dsimp [k] at hv
        split_ifs at hv <;> omega
      let y := Function.update x k (c k - (r : ℤ))
      have hybox : y ∈ largeCubeFinset c r := update_mem_largeCube c hxbox k ⟨le_rfl,by omega⟩
      have hxy : G.Reachable x y := boundary_update_reachable G c hopen hxbox hkj
        (Or.inr hu) ⟨le_rfl,by omega⟩
      have hyk : y k = c k - (r : ℤ) := Function.update_self _ _ _
      let z := Function.update y j (c j - (r : ℤ))
      have hyz : G.Reachable y z := boundary_update_reachable G c hopen hybox hkj.symm
        (Or.inl hyk) htarget
      have hzbox : z ∈ largeCubeFinset c r := update_mem_largeCube c hybox j htarget
      exact hxy.trans (hyz.trans (hfinish z hzbox (Function.update_self _ _ _)))
  · let y := Function.update x j (c j - (r : ℤ))
    have hxy : G.Reachable x y := boundary_update_reachable G c hopen hxbox (Ne.symm hij) hface htarget
    exact hxy.trans (hfinish y (update_mem_largeCube c hxbox j htarget) (Function.update_self _ _ _))

end QuantumPercolation.Finite
