import QuantumPercolation.RedrawFailure

/-! The exact parent data entering the radial probability bound. -/
namespace QuantumPercolation
open LatticeProb Finite
variable {d : ℕ} (C : Finset (CellIndex d)) (F : Set (CellIndex d))

theorem coe_frozenCols : (frozenCols C F : Set (oddCellSet C)) =
    {i | (cellEquiv d).symm i.val ∈ F} := by
  ext i
  simp [frozenCols,columnCell]

theorem diam_frozenCols {h : ℕ} (hd : diameterBound F h) :
    let P := oddCellSet C
    let T := frozenCols C F
    ∀ i ∈ T, ∀ j ∈ T, frozenLabel (boxDistance P) (T : Set P) i =
      frozenLabel (boxDistance P) (T : Set P) j → boxDistance P i j ≤ ⌊(h:ℝ)^(4/5:ℝ)⌋₊ := by
  intro P T i hi j hj
  have he := coe_frozenCols C F
  unfold T at *
  rw [he]
  exact parent_frozenLabel_diameter C F hd i (he ▸ (show i ∈ (frozenCols C F : Set P) from hi))
    j (he ▸ (show j ∈ (frozenCols C F : Set P) from hj))

theorem sampled_goodChildren {h s : ℕ} (hd : 0 < d) (hh : 1 ≤ h) (hs : h ≤ s)
    (c : Site d) (shape : CellIndex d → Star d) (a : CellIndex d → Bool) (z m : ℝ) :
    let C := cellBox c s
    let G := exceptionalSites C (badSiteUnion (scaleChildBox h) (failedActivationTest shape h z m F a))
    GoodChildren (oddCellSet C) (fun i => shape ((cellEquiv d).symm i))
      (frozenCols C F) (testOccupied C F a) (parentExceptionalColumns C G) h (2^(d-1)*h^d) z m := by
  intro C G
  have he : (frozenCols C F : Set (oddCellSet C)) = (testFree C F)ᶜ := by
    ext i
    simp [coe_frozenCols,testFree]
  rw [he]
  exact goodChildren_of_badSiteUnion hd hh hs c F shape a z m _
    (fun i hi => (mem_parentExceptionalColumns C G i).mpr
      (mem_exceptionalSites.mpr ⟨mem_oddCellSet_iff.mp i.property,hi⟩))

end QuantumPercolation
