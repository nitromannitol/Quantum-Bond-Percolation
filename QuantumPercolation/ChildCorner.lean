import QuantumPercolation.CellBoxes

/-! Choosing a child of side h at any point of a parent box, including its faces. -/

namespace QuantumPercolation
open LatticeProb
variable {d : ℕ} {n : Site d} {x : CellIndex d} {s h : ℕ}

def childCorner (n : Site d) (s h : ℕ) (x : CellIndex d) : Site d :=
  fun i => max (n i) (min (x.1 i - (h : ℤ) / 2) (n i + s - h))

theorem child_subset (hs : h ≤ s) :
    cellBox (childCorner n s h x) h ⊆ cellBox n s := by
  intro y hy
  rw [mem_cellBox] at hy ⊢
  intro i
  specialize hy i
  unfold childCorner at hy
  omega

theorem child_margin {y : CellIndex d} (hy : y ∈ cellBox n s)
    (hd : 4 * cellDist x y < h) : y ∈ cellBox (childCorner n s h x) h := by
  have hl : latticeDist x.1 y.1 ≤ cellDist x y := le_max_left _ _
  rw [mem_cellBox] at hy ⊢
  intro i
  specialize hy i
  have hi := (latticeDist_le_iff _ _ _).mp hl i
  unfold childCorner
  omega

end QuantumPercolation
