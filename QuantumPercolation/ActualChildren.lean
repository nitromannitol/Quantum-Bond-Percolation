import QuantumPercolation.GoodChildren
import QuantumPercolation.ChildCorner
import QuantumPercolation.Probability.ConditionalBoxTest

/-! Every site outside the failed union has a tested child with the required margin. -/

namespace QuantumPercolation
open Finite LatticeProb
variable {d h s : ℕ}

theorem mem_oddCellSet_iff {C : Finset (CellIndex d)} {i : OddSite d} :
    i ∈ oddCellSet C ↔ (cellEquiv d).symm i ∈ C := by
  simp [oddCellSet]

theorem cellBox_diam_le {c : Site d} {x y : CellIndex d} (hh : 1 ≤ h)
    (hx : x ∈ cellBox c h) (hy : y ∈ cellBox c h) : cellDist x y ≤ h := by
  apply max_le
  · rw [latticeDist_le_iff]
    intro i
    have := (mem_cellBox _ _ _).mp hx i
    have := (mem_cellBox _ _ _).mp hy i
    omega
  · split <;> omega

theorem goodChildren_of_badSiteUnion (hd : 0 < d) (hh : 1 ≤ h) (hs : h ≤ s)
    (c : Site d) (F : Set (CellIndex d)) (shape : CellIndex d → Star d)
    (a : CellIndex d → Bool) (z m : ℝ) (G : Finset (oddCellSet (cellBox c s)))
    (hG : ∀ x : oddCellSet (cellBox c s), (cellEquiv d).symm x.val ∈
      badSiteUnion (scaleChildBox h) (failedActivationTest shape h z m F a) → x ∈ G) :
    GoodChildren (oddCellSet (cellBox c s)) (fun i => shape ((cellEquiv d).symm i))
      (testFree (cellBox c s) F)ᶜ (testOccupied (cellBox c s) F a) G h (2^(d-1)*h^d) z m := by
  classical
  intro x hx
  let u := (cellEquiv d).symm x.val
  let n := childCorner c s h u
  have hm (i : oddCellSet (cellBox c s)) (hi : 4 * boxDistance _ x i < h) :
      (cellEquiv d).symm i.val ∈ cellBox n h :=
    child_margin (mem_oddCellSet_iff.mp i.property) hi
  have hu : u ∈ cellBox n h := hm x (by
    rw [show boxDistance _ x x = 0 from cellDist_self _]; omega)
  have e : oddCellSet (cellBox n h) ⊆ oddCellSet (cellBox c s) :=
    fun _ hi => mem_oddCellSet_iff.mpr (child_subset hs (mem_oddCellSet_iff.mp hi))
  refine ⟨oddCellSet (cellBox n h),e,by rw [card_oddCellSet,card_cellBox n h hd],?_,
    fun i hi => mem_oddCellSet_iff.mpr (hm i hi),?_⟩
  · intro i
    change cellDist u ((cellEquiv d).symm i.val) ≤ h
    exact cellBox_diam_le (c := n) (x := u) (y := (cellEquiv d).symm i.val) hh hu (mem_oddCellSet_iff.mp i.property)
  · rw [compl_compl]
    change boxTest (oddCellSet (cellBox n h)) (fun i => shape ((cellEquiv d).symm i))
      (testOccupied (cellBox n h) F a) (testFree (cellBox n h) F) h z m
    by_contra hn
    apply hx
    apply hG
    refine ⟨(h,n),?_,le_rfl,show h ≤ 100*h by omega,hn⟩
    simpa [scaleChildBox,show h ≤ 100*h by omega] using hu

end QuantumPercolation
