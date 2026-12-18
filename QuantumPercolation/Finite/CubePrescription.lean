import QuantumPercolation.Finite.CubePatternAssignment

/-! The finite prescribed bond pattern, including the surrounding
all-open cube used to reroute access to infinity. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n r : ℕ}

/-- The full centered coordinate cube of integral radius r. -/
noncomputable def largeCubeFinset (c : Site d) (r : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ))

theorem mem_largeCubeFinset (c : Site d) (r : ℕ) (x : Site d) :
    x ∈ largeCubeFinset c r ↔ ∀ i, c i - (r : ℤ) ≤ x i ∧ x i ≤ c i + (r : ℤ) := by
  simp [largeCubeFinset, Fintype.mem_piFinset]

theorem largeCubeFinset_mono (c : Site d) {r s : ℕ} (hrs : r ≤ s) :
    largeCubeFinset c r ⊆ largeCubeFinset c s := by
  intro x hx
  rw [mem_largeCubeFinset] at hx ⊢
  intro i
  have h := hx i
  omega

theorem center_mem_largeCubeFinset (c : Site d) (r : ℕ) : c ∈ largeCubeFinset c r :=
  (mem_largeCubeFinset c r c).mpr fun _ => by omega

/-- All unoriented internal bonds of the large cube. -/
noncomputable def largeCubeBonds (c : Site d) (r : ℕ) : Finset (Bond d) :=
  ((largeCubeFinset c r) ×ˢ (Finset.univ : Finset (Fin d))).filter
    fun b => b.1 + unit b.2 ∈ largeCubeFinset c r

theorem mem_largeCubeBonds (c : Site d) (r : ℕ) (b : Bond d) :
    b ∈ largeCubeBonds c r ↔
      b.1 ∈ largeCubeFinset c r ∧ b.1 + unit b.2 ∈ largeCubeFinset c r := by
  simp [largeCubeBonds]

theorem positiveCube_mem_largeCube (c : Site d) (axis : Fin d) (x : CubeIndex d n) :
    positiveCube c axis x ∈ largeCubeFinset c n := by
  rw [mem_largeCubeFinset]
  intro i
  rw [positiveCube, cubeEmbedding_apply]
  have hx := (x i).isLt
  by_cases h : i = axis
  · simp [unit, h]
    omega
  · simp [unit, h]
    omega

theorem reflectedCube_mem_largeCube (c : Site d) (axis : Fin d) (x : CubeIndex d n) :
    reflectedCube c axis x ∈ largeCubeFinset c n := by
  rw [mem_largeCubeFinset]
  intro i
  change c i - (n : ℤ) ≤ c i + reflectAxis axis (unit axis + cubeSite x) i ∧
    c i + reflectAxis axis (unit axis + cubeSite x) i ≤ c i + (n : ℤ)
  have hx := (x i).isLt
  by_cases h : i = axis
  · simp [reflectAxis, cubeSite, unit, h]
    omega
  · simp [reflectAxis, cubeSite, unit, h]
    omega

theorem lattice_neighbor_mem_largeCube_succ (c : Site d) {x y : Site d}
    (hx : x ∈ largeCubeFinset c r) (hxy : (lattice d).Adj x y) :
    y ∈ largeCubeFinset c (r+1) := by
  rw [mem_largeCubeFinset] at hx ⊢
  obtain ⟨i, h | h⟩ := hxy
  · subst y
    intro j
    have hbound := hx j
    by_cases hji : j = i
    · subst j
      simp [unit]
      omega
    · simp [unit, hji]
      omega
  · have hy : y = x - unit i := by rw [h, add_sub_cancel_right]
    rw [hy]
    intro j
    have hbound := hx j
    by_cases hji : j = i
    · subst j
      simp [unit]
      omega
    · simp [unit, hji]
      omega

/-- The support of the antisymmetric pair as a finite set of vertices. -/
def reflectedPairSupport (c : Site d) (axis : Fin d) (n : ℕ) : Set (Site d) :=
  Set.range (positiveCube c axis : CubeIndex d n ↪ Site d) ∪
    Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d)

theorem reflectedPairSupport_subset_largeCube (c : Site d) (axis : Fin d) (n : ℕ) :
    reflectedPairSupport c axis n ⊆ (largeCubeFinset c n : Set (Site d)) := by
  rintro x (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · exact positiveCube_mem_largeCube c axis a
  · exact reflectedCube_mem_largeCube c axis a

theorem mem_largeCubeBonds_of_pair_touched (c : Site d) (axis : Fin d) (n : ℕ)
    (b : Bond d)
    (hb : b.1 ∈ reflectedPairSupport c axis n ∨ b.1 + unit b.2 ∈ reflectedPairSupport c axis n) :
    b ∈ largeCubeBonds c (n+1) := by
  rw [mem_largeCubeBonds]
  rcases hb with hx | hy
  · have hm := reflectedPairSupport_subset_largeCube c axis n hx
    exact ⟨largeCubeFinset_mono c (Nat.le_succ n) hm,
      lattice_neighbor_mem_largeCube_succ c hm ⟨b.2, Or.inl rfl⟩⟩
  · have hm := reflectedPairSupport_subset_largeCube c axis n hy
    exact ⟨lattice_neighbor_mem_largeCube_succ c hm ⟨b.2, Or.inr rfl⟩,
      largeCubeFinset_mono c (Nat.le_succ n) hm⟩

/-- The isolated-cube prescription sets every incident bond according
to whether both endpoints belong to the cube. -/
noncomputable def prescribeIsolatedCube (ω : Config d) (base : Site d) (n : ℕ) : Config d := by
  classical
  let e : CubeIndex d n ↪ Site d := cubeEmbedding base
  let S := Set.range e
  exact fun b => if b ∈ cubeIncidentBonds e then decide (b.1 ∈ S ∧ b.1 + unit b.2 ∈ S)
    else ω b

theorem prescribeIsolatedCube_pattern (ω : Config d) (base : Site d) (n : ℕ) :
    IsolatedCubePattern (prescribeIsolatedCube ω base n) base n := by
  classical
  apply isolatedCubePattern_of_assignment
  dsimp only
  intro x i hx
  let e : CubeIndex d n ↪ Site d := cubeEmbedding base
  have hb : (x,i) ∈ cubeIncidentBonds e := hx.elim
    (cubeIncidentBonds_mem_of_left e) (cubeIncidentBonds_mem_of_right e)
  simp only [prescribeIsolatedCube, if_pos (show (x,i) ∈ cubeIncidentBonds (cubeEmbedding base : CubeIndex d n ↪ Site d) from hb), decide_eq_true_iff]

theorem prescribeIsolatedCube_eq_outside (ω : Config d) (base : Site d) (n : ℕ)
    {b : Bond d} (hb : b ∉ cubeIncidentBonds (cubeEmbedding base : CubeIndex d n ↪ Site d)) :
    prescribeIsolatedCube ω base n b = ω b := by
  classical
  simp [prescribeIsolatedCube, hb]

theorem prescribeIsolatedCube_eq_record (ω ω' : Config d) (base : Site d) (n : ℕ)
    {b : Bond d} (hb : b ∈ cubeIncidentBonds (cubeEmbedding base : CubeIndex d n ↪ Site d)) :
    prescribeIsolatedCube ω base n b = prescribeIsolatedCube ω' base n b := by
  classical
  simp [prescribeIsolatedCube, hb]

/-- Prescribe the manuscript's reflected-pair pattern in the closed
large cube of radius n+1. Fully exterior internal bonds are open;
cube-incident bonds follow the two-cube attachment predicate. -/
noncomputable def prescribeReflectedPair (ω : Config d) (c : Site d) (axis : Fin d)
    (n : ℕ) : Config d := by
  classical
  let S₁ := Set.range (positiveCube c axis : CubeIndex d n ↪ Site d)
  let S₂ := Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d)
  exact fun b => if b ∈ largeCubeBonds c (n+1) then
    if b.1 ∈ S₁ ∪ S₂ ∨ b.1 + unit b.2 ∈ S₁ ∪ S₂ then
      decide (pairAllowedEdge S₁ S₂ c (c+unit axis) (c-unit axis) b.1 (b.1+unit b.2))
    else true
  else ω b

theorem prescribeReflectedPair_pattern (ω : Config d) (c : Site d) (axis : Fin d)
    (n : ℕ) (hn : 0 < n) :
    ReflectedCubePattern (prescribeReflectedPair ω c axis n) c axis n hn := by
  classical
  apply reflectedCubePattern_of_assignment
  dsimp only
  intro x i hx
  have hb := mem_largeCubeBonds_of_pair_touched c axis n (x,i) hx
  simp only [prescribeReflectedPair, if_pos hb, if_pos hx, decide_eq_true_iff]

theorem prescribeReflectedPair_eq_outside (ω : Config d) (c : Site d) (axis : Fin d) (n : ℕ)
    {b : Bond d} (hb : b ∉ largeCubeBonds c (n+1)) :
    prescribeReflectedPair ω c axis n b = ω b := by
  classical
  simp [prescribeReflectedPair, hb]

/-- The assignment on the finite changed record is deterministic. -/
theorem prescribeReflectedPair_eq_record (ω ω' : Config d) (c : Site d) (axis : Fin d)
    (n : ℕ) {b : Bond d} (hb : b ∈ largeCubeBonds c (n+1)) :
    prescribeReflectedPair ω c axis n b = prescribeReflectedPair ω' c axis n b := by
  classical
  simp [prescribeReflectedPair, hb]

/-- Internal edges of the large cube clear of both small cubes are
open in the prescribed configuration. -/
theorem prescribeReflectedPair_clear_adj (ω : Config d) (c : Site d) (axis : Fin d)
    (n : ℕ) {x y : Site d}
    (hx : x ∈ largeCubeFinset c (n+1)) (hy : y ∈ largeCubeFinset c (n+1))
    (hxs : x ∉ reflectedPairSupport c axis n) (hys : y ∉ reflectedPairSupport c axis n)
    (hadj : (lattice d).Adj x y) : (openGraph (prescribeReflectedPair ω c axis n)).Adj x y := by
  classical
  obtain ⟨i, h | h⟩ := hadj
  · have hb := (mem_largeCubeBonds c (n+1) (x,i)).mpr ⟨hx, h ▸ hy⟩
    have hnot : ¬(x ∈ reflectedPairSupport c axis n ∨
        x+unit i ∈ reflectedPairSupport c axis n) := fun ht => ht.elim hxs (h ▸ hys)
    have ho : prescribeReflectedPair ω c axis n (x,i) = true := by
      dsimp [reflectedPairSupport] at hnot
      simp only [prescribeReflectedPair, if_pos hb, if_neg hnot]
    exact ⟨i, Or.inl ⟨h,ho⟩⟩
  · have hb := (mem_largeCubeBonds c (n+1) (y,i)).mpr ⟨hy, h ▸ hx⟩
    have hnot : ¬(y ∈ reflectedPairSupport c axis n ∨
        y+unit i ∈ reflectedPairSupport c axis n) := fun ht => ht.elim hys (h ▸ hxs)
    have ho : prescribeReflectedPair ω c axis n (y,i) = true := by
      dsimp [reflectedPairSupport] at hnot
      simp only [prescribeReflectedPair, if_pos hb, if_neg hnot]
    exact ⟨i, Or.inr ⟨h,ho⟩⟩

/-- Edges with at least one endpoint outside the large cube have
their original open state. -/
theorem prescribeReflectedPair_adj_of_outside (ω : Config d) (c : Site d) (axis : Fin d)
    (n : ℕ) {x y : Site d}
    (houtside : x ∉ largeCubeFinset c (n+1) ∨ y ∉ largeCubeFinset c (n+1))
    (hadj : (openGraph ω).Adj x y) :
    (openGraph (prescribeReflectedPair ω c axis n)).Adj x y := by
  obtain ⟨i, ⟨hxy, hop⟩ | ⟨hyx, hop⟩⟩ := hadj
  · have hb : (x,i) ∉ largeCubeBonds c (n+1) := by
      intro hb
      obtain ⟨hx,hy⟩ := (mem_largeCubeBonds c (n+1) (x,i)).mp hb
      exact houtside.elim (fun h => h hx) (fun h => h (hxy.symm ▸ hy))
    exact ⟨i, Or.inl ⟨hxy, (prescribeReflectedPair_eq_outside ω c axis n hb).trans hop⟩⟩
  · have hb : (y,i) ∉ largeCubeBonds c (n+1) := by
      intro hb
      obtain ⟨hy,hx⟩ := (mem_largeCubeBonds c (n+1) (y,i)).mp hb
      exact houtside.elim (fun h => h (hyx.symm ▸ hx)) (fun h => h hy)
    exact ⟨i, Or.inr ⟨hyx, (prescribeReflectedPair_eq_outside ω c axis n hb).trans hop⟩⟩

end QuantumPercolation.Finite
