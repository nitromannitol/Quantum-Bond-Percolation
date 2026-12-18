import QuantumPercolation.Finite.CubePattern

/-! Deterministic translation of the cube patterns, in the convention
that the translated configuration at x reads the original at x+a. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n : ℕ}

/-- Translation of bond records preserves the actual open graph after
translating the lattice endpoints by +a. -/
theorem openGraph_adj_translate_iff {ω ω' : Config d} (a : Site d)
    (htrans : ∀ x (i : Fin d), ω' (x,i) = ω (x+a,i)) (x y : Site d) :
    (openGraph ω').Adj x y ↔ (openGraph ω).Adj (x+a) (y+a) := by
  constructor
  · rintro ⟨i, ⟨hxy, hb⟩ | ⟨hyx, hb⟩⟩
    · exact ⟨i, Or.inl ⟨by rw [hxy]; abel, (htrans x i).symm.trans hb⟩⟩
    · exact ⟨i, Or.inr ⟨by rw [hyx]; abel, (htrans y i).symm.trans hb⟩⟩
  · rintro ⟨i, ⟨hxy, hb⟩ | ⟨hyx, hb⟩⟩
    · have he : y + a = x + unit i + a := hxy.trans (by abel)
      exact ⟨i, Or.inl ⟨add_right_cancel he, (htrans x i).trans hb⟩⟩
    · have he : x + a = y + unit i + a := hyx.trans (by abel)
      exact ⟨i, Or.inr ⟨add_right_cancel he, (htrans y i).trans hb⟩⟩

theorem cubeEmbedding_add_translate (a base : Site d) (x : CubeIndex d n) :
    cubeEmbedding base x + a = cubeEmbedding (base+a) x := by
  change base + cubeSite x + a = (base+a) + cubeSite x
  abel

theorem positiveCube_add_translate (a c : Site d) (axis : Fin d) (x : CubeIndex d n) :
    positiveCube c axis x + a = positiveCube (c+a) axis x := by
  change c + unit axis + cubeSite x + a = c + a + unit axis + cubeSite x
  abel

theorem reflectedCube_add_translate (a c : Site d) (axis : Fin d) (x : CubeIndex d n) :
    reflectedCube c axis x + a = reflectedCube (c+a) axis x := by
  change c + reflectAxis axis (unit axis + cubeSite x) + a =
    c + a + reflectAxis axis (unit axis + cubeSite x)
  abel

/-- An isolated cube found in the translated input is the actual
translated isolated cube in the original input. -/
theorem IsolatedCubePattern.of_translated {ω ω' : Config d} {base a : Site d}
    (htrans : ∀ x (i : Fin d), ω' (x,i) = ω (x+a,i))
    (h : IsolatedCubePattern ω' base n) : IsolatedCubePattern ω (base+a) n := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hlat : (lattice d).Adj (cubeEmbedding base i) (cubeEmbedding base j) := by
      apply (lattice_adj_add_left_iff a _ _).mp
      simpa only [add_comm a, cubeEmbedding_add_translate] using hij
    have ho := (openGraph_adj_translate_iff a htrans (cubeEmbedding base i)
      (cubeEmbedding base j)).mp (h.internalOpen i j hlat)
    simpa only [cubeEmbedding_add_translate] using ho
  · intro x hx i hop
    let y := x-a
    have hya : y+a=x := sub_add_cancel _ _
    have hyn : y ∉ Set.range (cubeEmbedding base : CubeIndex d n ↪ Site d) := by
      rintro ⟨j,hj⟩
      exact hx ⟨j, (cubeEmbedding_add_translate a base j).symm.trans
        ((congrArg (·+a) hj).trans hya)⟩
    have ho := (openGraph_adj_translate_iff a htrans y (cubeEmbedding base i)).mpr
      (by rwa [hya, cubeEmbedding_add_translate])
    exact h.exteriorClosed y hyn i ho

/-- A reflected pair in the translated input is the actual pair
attached to the translated center in the original graph. -/
theorem ReflectedCubePattern.of_translated {ω ω' : Config d} {c a : Site d}
    {axis : Fin d} {hn : 0 < n}
    (htrans : ∀ x (i : Fin d), ω' (x,i) = ω (x+a,i))
    (h : ReflectedCubePattern ω' c axis n hn) : ReflectedCubePattern ω (c+a) axis n hn := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hl : (lattice d).Adj (positiveCube c axis i) (positiveCube c axis j) := by
      apply (lattice_adj_add_left_iff a _ _).mp
      simpa only [add_comm a, positiveCube_add_translate] using hij
    have ho := (openGraph_adj_translate_iff a htrans (positiveCube c axis i)
      (positiveCube c axis j)).mp (h.positiveOpen i j hl)
    simpa only [positiveCube_add_translate] using ho
  · intro i j hij
    have hl : (lattice d).Adj (reflectedCube c axis i) (reflectedCube c axis j) := by
      apply (lattice_adj_add_left_iff a _ _).mp
      simpa only [add_comm a, reflectedCube_add_translate] using hij
    have ho := (openGraph_adj_translate_iff a htrans (reflectedCube c axis i)
      (reflectedCube c axis j)).mp (h.negativeOpen i j hl)
    simpa only [reflectedCube_add_translate] using ho
  · intro x hx i
    let y := x-a
    have hya : y+a=x := sub_add_cancel _ _
    have hyn : y ∉ Set.range (positiveCube c axis : CubeIndex d n ↪ Site d) := by
      rintro ⟨j,hj⟩
      exact hx ⟨j, (positiveCube_add_translate a c axis j).symm.trans
        ((congrArg (·+a) hj).trans hya)⟩
    have he := (openGraph_adj_translate_iff a htrans y (positiveCube c axis i)).symm
    rw [hya, positiveCube_add_translate] at he
    have hyc : y=c ↔ x=c+a := by
      exact ⟨fun h => hya.symm.trans (congrArg (·+a) h), fun h => add_right_cancel (hya.trans h)⟩
    exact (he.trans (h.positiveAttach y hyn i)).trans (and_congr hyc Iff.rfl)
  · intro x hx i
    let y := x-a
    have hya : y+a=x := sub_add_cancel _ _
    have hyn : y ∉ Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d) := by
      rintro ⟨j,hj⟩
      exact hx ⟨j, (reflectedCube_add_translate a c axis j).symm.trans
        ((congrArg (·+a) hj).trans hya)⟩
    have he := (openGraph_adj_translate_iff a htrans y (reflectedCube c axis i)).symm
    rw [hya, reflectedCube_add_translate] at he
    have hyc : y=c ↔ x=c+a := by
      exact ⟨fun h => hya.symm.trans (congrArg (·+a) h), fun h => add_right_cancel (hya.trans h)⟩
    exact (he.trans (h.negativeAttach y hyn i)).trans (and_congr hyc Iff.rfl)

/-- The full open component is transported by the same translation
as the bond records, including its infinitude. -/
theorem cluster_translate_image {ω ω' : Config d} (a c : Site d)
    (htrans : ∀ x (i : Fin d), ω' (x,i) = ω (x+a,i)) :
    (fun x => x+a) '' cluster ω' c = cluster ω (c+a) := by
  let e : (openGraph ω') ≃g (openGraph ω) :=
    { Equiv.addRight a with
      map_rel_iff' := fun {x y} => (openGraph_adj_translate_iff a htrans x y).symm }
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (SimpleGraph.Iso.reachable_iff (φ := e)).mpr hy
  · intro hx
    refine ⟨x-a, ?_, sub_add_cancel x a⟩
    apply (SimpleGraph.Iso.reachable_iff (φ := e)).mp
    change (openGraph ω).Reachable (c+a) (x-a+a)
    change (openGraph ω).Reachable (c+a) x at hx
    simpa using hx

theorem cluster_infinite_translate_iff {ω ω' : Config d} (a c : Site d)
    (htrans : ∀ x (i : Fin d), ω' (x,i) = ω (x+a,i)) :
    (cluster ω' c).Infinite ↔ (cluster ω (c+a)).Infinite := by
  rw [← cluster_translate_image a c htrans]
  exact (Set.infinite_image_iff (fun _ _ _ _ h => add_right_cancel h)).symm

end QuantumPercolation.Finite
