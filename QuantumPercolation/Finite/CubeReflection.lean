import QuantumPercolation.Finite.CubeWave

/-! Actual positive and reflected negative cubes attached to one
vertex of the integer lattice. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n : ℕ}

/-- Reflection of one lattice coordinate, fixing its zero hyperplane. -/
def reflectAxis (axis : Fin d) (x : Site d) : Site d :=
  fun i => if i = axis then -x i else x i

@[simp] theorem reflectAxis_reflectAxis (axis : Fin d) (x : Site d) :
    reflectAxis axis (reflectAxis axis x) = x := by
  funext i
  by_cases h : i = axis <;> simp [reflectAxis, h]

theorem reflectAxis_injective (axis : Fin d) : Function.Injective (reflectAxis axis) := by
  intro x y h
  simpa using congrArg (reflectAxis axis) h

theorem reflectAxis_add (axis : Fin d) (x y : Site d) :
    reflectAxis axis (x+y) = reflectAxis axis x + reflectAxis axis y := by
  funext i
  by_cases h : i = axis <;> simp [reflectAxis, h, add_comm]

theorem reflectAxis_unit (axis i : Fin d) :
    reflectAxis axis (unit i) = if i = axis then -unit i else unit i := by
  funext j
  by_cases h : i = axis <;> by_cases hj : j = axis <;>
    simp [reflectAxis, unit, h, hj, Ne.symm]

/-- Translation is an adjacency automorphism of the actual lattice. -/
theorem lattice_adj_add_left_iff (base x y : Site d) :
    (lattice d).Adj (base+x) (base+y) ↔ (lattice d).Adj x y := by
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inl (add_left_cancel (by simpa [add_assoc] using h :
        base+y = base+(x+unit i)))⟩
    · exact ⟨i, Or.inr (add_left_cancel (by simpa [add_assoc] using h :
        base+x = base+(y+unit i)))⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inl (by simpa [add_assoc] using congrArg (base+·) h)⟩
    · exact ⟨i, Or.inr (by simpa [add_assoc] using congrArg (base+·) h)⟩

/-- Reflecting one coordinate preserves nearest-neighbor adjacency. -/
theorem lattice_adj_reflectAxis_iff (axis : Fin d) (x y : Site d) :
    (lattice d).Adj (reflectAxis axis x) (reflectAxis axis y) ↔ (lattice d).Adj x y := by
  have hf (x y : Site d) (h : (lattice d).Adj x y) :
      (lattice d).Adj (reflectAxis axis x) (reflectAxis axis y) := by
    obtain ⟨i, he | he⟩ := h
    · have ht := congrArg (reflectAxis axis) he
      rw [reflectAxis_add, reflectAxis_unit] at ht
      by_cases hi : i = axis
      · rw [if_pos hi, ← sub_eq_add_neg] at ht
        exact ⟨i, Or.inr (sub_eq_iff_eq_add.mp ht.symm)⟩
      · exact ⟨i, Or.inl (by simpa [hi] using ht)⟩
    · have ht := congrArg (reflectAxis axis) he
      rw [reflectAxis_add, reflectAxis_unit] at ht
      by_cases hi : i = axis
      · rw [if_pos hi, ← sub_eq_add_neg] at ht
        exact ⟨i, Or.inl (sub_eq_iff_eq_add.mp ht.symm)⟩
      · exact ⟨i, Or.inr (by simpa [hi] using ht)⟩
  exact ⟨fun h => by simpa using hf _ _ h, hf x y⟩

/-- The manuscript cube on the positive side of the attachment vertex. -/
def positiveCube (c : Site d) (axis : Fin d) : CubeIndex d n ↪ Site d :=
  cubeEmbedding (c + unit axis)

/-- The same cube reflected through the axis-zero hyperplane about
the attachment vertex. -/
def reflectedCube (c : Site d) (axis : Fin d) : CubeIndex d n ↪ Site d :=
  ⟨fun x => c + reflectAxis axis (unit axis + cubeSite x),
    fun _ _ h => cubeSite_injective (add_left_cancel (reflectAxis_injective axis (add_left_cancel h)))⟩

theorem positiveCube_axis (c : Site d) (axis : Fin d) (x : CubeIndex d n) :
    positiveCube c axis x axis = c axis + 1 + (x axis).val := by
  rw [positiveCube, cubeEmbedding_apply]
  simp [unit]

theorem reflectedCube_axis (c : Site d) (axis : Fin d) (x : CubeIndex d n) :
    reflectedCube c axis x axis = c axis - (1 + (x axis).val) := by
  change c axis + reflectAxis axis (unit axis + cubeSite x) axis = _
  simp [reflectAxis, cubeSite, unit, sub_eq_add_neg, add_comm]

theorem positiveCube_adj_iff (c : Site d) (axis : Fin d) (x y : CubeIndex d n) :
    (lattice d).Adj (positiveCube c axis x) (positiveCube c axis y) ↔
      (lattice d).Adj (cubeSite x) (cubeSite y) :=
  lattice_adj_add_left_iff (c + unit axis) _ _

theorem reflectedCube_adj_iff (c : Site d) (axis : Fin d) (x y : CubeIndex d n) :
    (lattice d).Adj (reflectedCube c axis x) (reflectedCube c axis y) ↔
      (lattice d).Adj (cubeSite x) (cubeSite y) := by
  change (lattice d).Adj (c + reflectAxis axis (unit axis + cubeSite x))
    (c + reflectAxis axis (unit axis + cubeSite y)) ↔ _
  rw [lattice_adj_add_left_iff, lattice_adj_reflectAxis_iff, lattice_adj_add_left_iff]

theorem positiveCube_disjoint_reflectedCube (c : Site d) (axis : Fin d) :
    Disjoint (Set.range (positiveCube c axis : CubeIndex d n ↪ Site d))
      (Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d)) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, rfl⟩ ⟨b, h⟩
  have hcoord := congrFun h axis
  rw [positiveCube_axis, reflectedCube_axis] at hcoord
  omega

theorem not_mem_positiveCube (c : Site d) (axis : Fin d) :
    c ∉ Set.range (positiveCube c axis : CubeIndex d n ↪ Site d) := by
  rintro ⟨x, h⟩
  have hcoord := congrFun h axis
  rw [positiveCube_axis] at hcoord
  omega

theorem not_mem_reflectedCube (c : Site d) (axis : Fin d) :
    c ∉ Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d) := by
  rintro ⟨x, h⟩
  have hcoord := congrFun h axis
  rw [reflectedCube_axis] at hcoord
  omega

/-- The corner neighboring the attachment vertex in both cubes. -/
def cubeCorner (d n : ℕ) (hn : 0 < n) : CubeIndex d n := fun _ => ⟨0, hn⟩

theorem positiveCube_corner (c : Site d) (axis : Fin d) (hn : 0 < n) :
    positiveCube c axis (cubeCorner d n hn) = c + unit axis := by
  funext i
  simp [positiveCube, cubeEmbedding_apply, cubeCorner]

theorem reflectedCube_corner (c : Site d) (axis : Fin d) (hn : 0 < n) :
    reflectedCube c axis (cubeCorner d n hn) = c - unit axis := by
  have hzero : cubeSite (cubeCorner d n hn) = 0 := by
    funext i
    rfl
  change c + reflectAxis axis (unit axis + cubeSite (cubeCorner d n hn)) = _
  rw [hzero, add_zero, reflectAxis_unit, if_pos rfl, sub_eq_add_neg]

end QuantumPercolation.Finite
