import QuantumPercolation.CountRefresh
import QuantumPercolation.Finite.ParentRadius
import QuantumPercolation.Probability.CountingRadial

/-! Decomposition into initially fixed, restored, and still free columns. -/
namespace QuantumPercolation
open Finite
noncomputable section
open scoped Classical
variable {d : ℕ} (C : Finset (CellIndex d)) (F : Set (CellIndex d))
  (G : Finset (CellIndex d)) (a : CellIndex d → Bool)

def frozenCols := Finset.univ.filter fun i : oddCellSet C => columnCell C i ∈ F

def redrawCols := Finset.univ.filter fun i : oddCellSet C =>
  columnCell C i ∉ F ∧ columnCell C i ∉ G

def restoredCols := (parentExceptionalColumns C G).filter fun i =>
  columnCell C i ∉ F ∧ a (columnCell C i) = true

def fixedCols (i : oddCellSet C) : Bool :=
  decide (columnCell C i ∈ F ∧ a (columnCell C i) = true)

theorem mem_redrawCols (i : oddCellSet C) : i ∈ redrawCols C F G ↔
    columnCell C i ∉ F ∧ columnCell C i ∉ G := by simp [redrawCols]

theorem mem_restoredCols (i : oddCellSet C) : i ∈ restoredCols C F G a ↔
    columnCell C i ∈ G ∧ columnCell C i ∉ F ∧ a (columnCell C i) = true := by
  rw [restoredCols,Finset.mem_filter,mem_parentExceptionalColumns]
  rfl

theorem radius_redraw_pos (hG : G.Nonempty) (i : oddCellSet C) (hi : i ∈ redrawCols C F G) :
    1 ≤ parentRadius G hG i.val := by
  obtain ⟨g,hg,he⟩ := parentRadius_attained hG i.val
  rw [← he]
  have hn : g ≠ (cellEquiv d).symm i.val := by
    rintro rfl
    exact ((mem_redrawCols C F G i).mp hi).2 hg
  exact le_max_of_le_right (by simp [hn])

def seenCols (hG : G.Nonempty) (ρ : ℕ) :=
  (Finset.univ \ redrawCols C F G) ∪
    radialStrip (redrawCols C F G) (fun i => parentRadius G hG i.val) 1 (ρ^59)

theorem mem_seenCols (hG : G.Nonempty) (ρ : ℕ) (i : oddCellSet C) :
    i ∈ seenCols C F G hG ρ ↔ columnCell C i ∈ parentIntermediateFrozen F G ρ := by
  simp only [seenCols,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,mem_radialStrip,
    columnCell,mem_parentIntermediateFrozen_iff hG]
  by_cases hi : i ∈ redrawCols C F G
  · have hn := ((mem_redrawCols C F G i).mp hi).1
    unfold columnCell at hn
    simp [hi,hn,radius_redraw_pos C F G hG i hi]
  have hn := mt (mem_redrawCols C F G i).mpr hi
  simp only [hi,not_false_eq_true,true_or,true_iff]
  by_cases hf : columnCell C i ∈ F
  · exact Or.inl hf
  have hg : columnCell C i ∈ G := by by_contra h; exact hn ⟨hf,h⟩
  exact Or.inr (by rw [parentRadius_eq_zero_of_mem hG _ hg]; omega)

theorem redrawSample_bit (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ) (w : CellSample d)
    (v : oddCellSet C → Bool) (i : oddCellSet C) :
    (redrawSample L m z n C w v (columnCell C i)).1 =
      if i ∈ redrawCols C (frozenCells L m z n w) (exceptionalSites C (badCells L m z n w))
        then v i else (w (columnCell C i)).1 := by
  have hi : columnCell C i ∈ C := mem_oddCellSet_iff.mp i.property
  simp [redrawSample,refreshBits,(columnCell_injective C).extend_apply,redrawCells,
    mem_redrawCols,mem_exceptionalSites,hi]

end
end QuantumPercolation
