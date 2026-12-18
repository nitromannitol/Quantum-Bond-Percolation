import QuantumPercolation.Finite.ParentTestSets
import QuantumPercolation.Finite.OddDistanceTo

/-! The parent radial distance agreeing with the actual intermediate
exposed-record region. -/

namespace QuantumPercolation.Finite

variable {d : ℕ}

/-- Actual distance to the nonempty exceptional set, expressed on
odd-site columns and the original cell-indexed exceptional set. -/
noncomputable def parentRadius (G : Finset (CellIndex d)) (hG : G.Nonempty) (i : OddSite d) : ℕ :=
  oddDistanceTo (oddCellSet G) (show (oddCellSet G).Nonempty from hG.map) i

theorem parentRadius_le {G : Finset (CellIndex d)} (hG : G.Nonempty)
    (i : OddSite d) {g : CellIndex d} (hg : g ∈ G) :
    parentRadius G hG i ≤ cellDist g ((cellEquiv d).symm i) := by
  have hmem : cellEquiv d g ∈ oddCellSet G := Finset.mem_map.mpr ⟨g, hg, rfl⟩
  have h := oddDistanceTo_le (show (oddCellSet G).Nonempty from hG.map) i hmem
  simpa [parentRadius, oddDistance, cellDist_comm] using h

theorem parentRadius_attained {G : Finset (CellIndex d)} (hG : G.Nonempty) (i : OddSite d) :
    ∃ g ∈ G, cellDist g ((cellEquiv d).symm i) = parentRadius G hG i := by
  obtain ⟨v, hv, he⟩ := exists_oddDistanceTo_eq (show (oddCellSet G).Nonempty from hG.map) i
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hv
  exact ⟨g, hg, by simpa [parentRadius, oddDistance, cellDist_comm] using he⟩

theorem parentRadius_le_add {G : Finset (CellIndex d)} (hG : G.Nonempty) (i j : OddSite d) :
    parentRadius G hG i ≤ parentRadius G hG j + oddDistance i j :=
  oddDistanceTo_le_add (show (oddCellSet G).Nonempty from hG.map) i j

theorem parentRadius_eq_zero_of_mem {G : Finset (CellIndex d)} (hG : G.Nonempty)
    (i : OddSite d) (hi : (cellEquiv d).symm i ∈ G) :
    parentRadius G hG i = 0 := by
  have h := parentRadius_le hG i hi
  simpa using h

theorem parentRadius_lt_iff {G : Finset (CellIndex d)} (hG : G.Nonempty) (i : OddSite d) (R : ℕ) :
    parentRadius G hG i < R ↔ ∃ g ∈ G, cellDist g ((cellEquiv d).symm i) < R := by
  constructor
  · intro hi
    obtain ⟨g, hg, h⟩ := parentRadius_attained hG i
    exact ⟨g, hg, h.trans_lt hi⟩
  · rintro ⟨g, hg, h⟩
    exact (parentRadius_le hG i hg).trans_lt h

/-- The actual count cutoff agrees with the radial shell exposure
in the finite parent sample. -/
theorem mem_parentIntermediateFrozen_iff {F : Set (CellIndex d)} {G : Finset (CellIndex d)}
    (hG : G.Nonempty) (i : OddSite d) (ρ : ℕ) :
    (cellEquiv d).symm i ∈ parentIntermediateFrozen F G ρ ↔
      (cellEquiv d).symm i ∈ F ∨ parentRadius G hG i < 1 + ρ ^ 59 := by
  exact or_congr Iff.rfl (parentRadius_lt_iff hG i _).symm

end QuantumPercolation.Finite
