import QuantumPercolation.Finite.CubeReflection
import QuantumPercolation.Finite.CubeExtension

/-! The isolated-cube and attached reflected-pair bond patterns,
with compactly supported normalized eigenvectors of the actual H. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n : ℕ}

/-- All internal nearest-neighbor bonds are open, and every exterior
bond is closed. -/
structure IsolatedCubePattern (ω : Config d) (base : Site d) (n : ℕ) : Prop where
  internalOpen : ∀ i j : CubeIndex d n,
    (lattice d).Adj (cubeEmbedding base i) (cubeEmbedding base j) →
    (openGraph ω).Adj (cubeEmbedding base i) (cubeEmbedding base j)
  exteriorClosed : ∀ x ∉ Set.range (cubeEmbedding base : CubeIndex d n ↪ Site d),
    ∀ i : CubeIndex d n, ¬(openGraph ω).Adj x (cubeEmbedding base i)

/-- The two actual reflected cubes have open internal bonds and only
the two designated connections to their common exterior vertex. -/
structure ReflectedCubePattern (ω : Config d) (c : Site d) (axis : Fin d) (n : ℕ) (hn : 0 < n) : Prop where
  positiveOpen : ∀ i j : CubeIndex d n,
    (lattice d).Adj (positiveCube c axis i) (positiveCube c axis j) →
    (openGraph ω).Adj (positiveCube c axis i) (positiveCube c axis j)
  negativeOpen : ∀ i j : CubeIndex d n,
    (lattice d).Adj (reflectedCube c axis i) (reflectedCube c axis j) →
    (openGraph ω).Adj (reflectedCube c axis i) (reflectedCube c axis j)
  positiveAttach : ∀ x ∉ Set.range (positiveCube c axis : CubeIndex d n ↪ Site d),
    ∀ i : CubeIndex d n, (openGraph ω).Adj x (positiveCube c axis i) ↔
      x = c ∧ i = cubeCorner d n hn
  negativeAttach : ∀ x ∉ Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d),
    ∀ i : CubeIndex d n, (openGraph ω).Adj x (reflectedCube c axis i) ↔
      x = c ∧ i = cubeCorner d n hn

/-- Every open bond is a nearest-neighbor lattice bond. -/
theorem lattice_adj_of_openGraph_adj {ω : Config d} {x y : Site d} (h : (openGraph ω).Adj x y) :
    (lattice d).Adj x y := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl h.1⟩
  · exact ⟨i, Or.inr h.1⟩

theorem IsolatedCubePattern.internal {ω : Config d} {base : Site d}
    (h : IsolatedCubePattern ω base n) : CubeInternalBonds ω (cubeEmbedding (n := n) base) := by
  intro i j
  exact ⟨fun h' => (lattice_adj_add_left_iff base _ _).mp (lattice_adj_of_openGraph_adj h'),
    fun h' => h.internalOpen i j ((lattice_adj_add_left_iff base _ _).mpr h')⟩

theorem ReflectedCubePattern.positiveInternal {ω : Config d} {c : Site d} {axis : Fin d}
    {hn : 0 < n} (h : ReflectedCubePattern ω c axis n hn) :
    CubeInternalBonds ω (positiveCube (n := n) c axis) := by
  intro i j
  exact ⟨fun h' => (positiveCube_adj_iff c axis i j).mp (lattice_adj_of_openGraph_adj h'),
    fun h' => h.positiveOpen i j ((positiveCube_adj_iff c axis i j).mpr h')⟩

theorem ReflectedCubePattern.negativeInternal {ω : Config d} {c : Site d} {axis : Fin d}
    {hn : 0 < n} (h : ReflectedCubePattern ω c axis n hn) :
    CubeInternalBonds ω (reflectedCube (n := n) c axis) := by
  intro i j
  exact ⟨fun h' => (reflectedCube_adj_iff c axis i j).mp (lattice_adj_of_openGraph_adj h'),
    fun h' => h.negativeOpen i j ((reflectedCube_adj_iff c axis i j).mpr h')⟩

/-- A normalized finite cube mode gives a normalized compactly
supported full-lattice eigenvector on the isolated cube pattern. -/
theorem IsolatedCubePattern.exists_eigenvector {ω : Config d} {base : Site d}
    (h : IsolatedCubePattern ω base n)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n)) (hnorm : ‖v‖ = 1)
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    ∃ w : Waves (Site d), ‖w‖ = 1 ∧ H ω w = (energy : ℂ) • w ∧
      ∀ x ∉ Set.range (cubeEmbedding base : CubeIndex d n ↪ Site d), w x = 0 := by
  obtain ⟨w, hn, he, hs⟩ := exists_normalized_lattice_eigenvector ω
    (embeddedCubeWave_ne_zero (cubeEmbedding base) v hnorm)
    (embeddedCubeWave_isolated_eigen ω (cubeEmbedding base) h.internal h.exteriorClosed v hv)
  exact ⟨w, hn, he, fun x hx => hs x (embeddedCubeWave_outside _ _ hx)⟩

/-- The opposite reflected modes cancel exactly at their shared
attachment vertex and give a normalized eigenvector of the actual
full-lattice operator. -/
theorem ReflectedCubePattern.exists_eigenvector {ω : Config d} {c : Site d} {axis : Fin d}
    {hn : 0 < n} (h : ReflectedCubePattern ω c axis n hn)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n)) (hnorm : ‖v‖ = 1)
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    ∃ w : Waves (Site d), ‖w‖ = 1 ∧ H ω w = (energy : ℂ) • w ∧
      ∀ x ∉ Set.range (positiveCube c axis : CubeIndex d n ↪ Site d) ∪
        Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d), w x = 0 := by
  obtain ⟨w, hw, he, hs⟩ := exists_normalized_lattice_eigenvector ω
    (embeddedCubeWave_pair_ne_zero (positiveCube c axis) (reflectedCube c axis)
      (positiveCube_disjoint_reflectedCube c axis) v hnorm)
    (embeddedCubeWave_pair_eigen ω (positiveCube c axis) (reflectedCube c axis)
      h.positiveInternal h.negativeInternal c (cubeCorner d n hn)
      (not_mem_positiveCube c axis) (not_mem_reflectedCube c axis)
      h.positiveAttach h.negativeAttach v hv)
  refine ⟨w, hw, he, ?_⟩
  intro x hx
  apply hs
  rw [lp.coeFn_sub, Pi.sub_apply, embeddedCubeWave_outside _ _ (fun h => hx (Or.inl h)),
    embeddedCubeWave_outside _ _ (fun h => hx (Or.inr h)), sub_zero]

end QuantumPercolation.Finite
