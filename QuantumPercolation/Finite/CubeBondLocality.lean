import QuantumPercolation.Finite.CubePattern

/-! The actual cube-pattern events depend on finite sets of incident
unoriented bonds. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n : ℕ}

/-- All bonds with an endpoint in an embedded cube, including its
outer boundary. -/
noncomputable def cubeIncidentBonds (e : CubeIndex d n ↪ Site d) : Finset (Bond d) :=
  Finset.univ.biUnion fun x =>
    Finset.univ.image fun k : Fin d × Bool =>
      if k.2 then (e x,k.1) else (e x - unit k.1,k.1)

theorem cubeIncidentBonds_mem_of_left (e : CubeIndex d n ↪ Site d) {x : Site d} {i : Fin d}
    (hx : x ∈ Set.range e) : (x,i) ∈ cubeIncidentBonds e := by
  obtain ⟨j, rfl⟩ := hx
  classical
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨(i,true), Finset.mem_univ _, rfl⟩⟩

theorem cubeIncidentBonds_mem_of_right (e : CubeIndex d n ↪ Site d) {x : Site d} {i : Fin d}
    (hx : x + unit i ∈ Set.range e) : (x,i) ∈ cubeIncidentBonds e := by
  obtain ⟨j,hj⟩ := hx
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i,false), Finset.mem_univ _, ?_⟩⟩
  simp [hj]

/-- Only the incident bond record is used for open adjacency to a
cube site. -/
theorem openGraph_adj_congr_cube (e : CubeIndex d n ↪ Site d) {ω ω' : Config d}
    (h : ∀ b ∈ cubeIncidentBonds e, ω b = ω' b) {x y : Site d} (hy : y ∈ Set.range e) :
    (openGraph ω).Adj x y ↔ (openGraph ω').Adj x y := by
  have he {u v : Config d} (hag : ∀ b ∈ cubeIncidentBonds e, u b = v b) :
      (openGraph u).Adj x y → (openGraph v).Adj x y := by
    rintro ⟨i, ⟨hxy, hop⟩ | ⟨hyx, hop⟩⟩
    · have hb : (x,i) ∈ cubeIncidentBonds e :=
        cubeIncidentBonds_mem_of_right e (hxy ▸ hy)
      exact ⟨i, Or.inl ⟨hxy, (hag _ hb).symm.trans hop⟩⟩
    · have hb : (y,i) ∈ cubeIncidentBonds e := cubeIncidentBonds_mem_of_left e hy
      exact ⟨i, Or.inr ⟨hyx, (hag _ hb).symm.trans hop⟩⟩
  exact ⟨he h, he (fun b hb => (h b hb).symm)⟩

theorem isolatedCubePattern_congr_bonds {base : Site d} {ω ω' : Config d}
    (h : ∀ b ∈ cubeIncidentBonds (cubeEmbedding base : CubeIndex d n ↪ Site d), ω b = ω' b) :
    IsolatedCubePattern ω base n ↔ IsolatedCubePattern ω' base n := by
  let e : CubeIndex d n ↪ Site d := cubeEmbedding base
  have he {u v : Config d} (hag : ∀ b ∈ cubeIncidentBonds e, u b = v b)
      (hp : IsolatedCubePattern u base n) : IsolatedCubePattern v base n := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact (openGraph_adj_congr_cube e hag ⟨j,rfl⟩).mp (hp.internalOpen i j hij)
    · intro x hx i
      exact fun h => hp.exteriorClosed x hx i ((openGraph_adj_congr_cube e hag ⟨i,rfl⟩).mpr h)
  exact ⟨he h, he (fun b hb => (h b hb).symm)⟩

/-- All incident bonds of the two reflected cubes are the only
coordinates needed for this eigenvector-supporting bond pattern. -/
noncomputable def reflectedPairBonds (c : Site d) (axis : Fin d) (n : ℕ) : Finset (Bond d) :=
  cubeIncidentBonds (positiveCube c axis : CubeIndex d n ↪ Site d) ∪
    cubeIncidentBonds (reflectedCube c axis : CubeIndex d n ↪ Site d)

theorem reflectedCubePattern_congr_bonds {c : Site d} {axis : Fin d} {hn : 0 < n}
    {ω ω' : Config d} (h : ∀ b ∈ reflectedPairBonds c axis n, ω b = ω' b) :
    ReflectedCubePattern ω c axis n hn ↔ ReflectedCubePattern ω' c axis n hn := by
  let e₁ : CubeIndex d n ↪ Site d := positiveCube c axis
  let e₂ : CubeIndex d n ↪ Site d := reflectedCube c axis
  have he {u v : Config d} (hag : ∀ b ∈ reflectedPairBonds c axis n, u b = v b)
      (hp : ReflectedCubePattern u c axis n hn) : ReflectedCubePattern v c axis n hn := by
    have h₁ : ∀ b ∈ cubeIncidentBonds e₁, u b = v b :=
      fun b hb => hag b (Finset.mem_union_left _ hb)
    have h₂ : ∀ b ∈ cubeIncidentBonds e₂, u b = v b :=
      fun b hb => hag b (Finset.mem_union_right _ hb)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact (openGraph_adj_congr_cube e₁ h₁ ⟨j,rfl⟩).mp (hp.positiveOpen i j hij)
    · intro i j hij
      exact (openGraph_adj_congr_cube e₂ h₂ ⟨j,rfl⟩).mp (hp.negativeOpen i j hij)
    · intro x hx i
      exact (openGraph_adj_congr_cube e₁ h₁ ⟨i,rfl⟩).symm.trans (hp.positiveAttach x hx i)
    · intro x hx i
      exact (openGraph_adj_congr_cube e₂ h₂ ⟨i,rfl⟩).symm.trans (hp.negativeAttach x hx i)
  exact ⟨he h, he (fun b hb => (h b hb).symm)⟩

end QuantumPercolation.Finite
