import QuantumPercolation.ColumnRedraw
import QuantumPercolation.Probability.CountingStopOrder
import QuantumPercolation.Finite.RestoredCount

/-! Exact clamped counts after adding back the occupied exceptional columns. -/
namespace QuantumPercolation
open Finite
noncomputable section
open scoped Classical
variable {d : ℕ} (C : Finset (CellIndex d)) (F : Set (CellIndex d))
  (G : Finset (CellIndex d)) (a : CellIndex d → Bool)

theorem bit_fixedCols (i : oddCellSet C) :
    bitActivation (fixedCols C F a i) = binaryActivation (testOccupied C F a) i := by
  simp [bitActivation,fixedCols,binaryActivation,testOccupied,columnCell]

theorem restored_assignment (hG : G.Nonempty) (ρ : ℕ) (v : oddCellSet C → Bool)
    (a' : CellIndex d → Bool)
    (ha : ∀ i, a' (columnCell C i) = if i ∈ redrawCols C F G then v i else a (columnCell C i))
    (u : Bool) :
    let E := redrawCols C F G
    let seen := seenCols C F G hG ρ
    let S := parentIntermediateFrozen F G ρ
    (bitActivation ∘ (fun i => if i ∈ E then fillFree seen v u i else fixedCols C F a i)) +
      binaryActivation (restoredCols C F G a : Set (oddCellSet C)) =
      binaryActivation (testOccupied C S a' ∪ {i | i ∈ testFree C S ∧ u = true}) := by
  intro E seen S
  funext i
  change bitActivation (if i ∈ E then fillFree seen v u i else fixedCols C F a i) +
    binaryActivation (restoredCols C F G a : Set (oddCellSet C)) i =
    binaryActivation {j : oddCellSet C | (columnCell C j ∈ S ∧ a' (columnCell C j) = true) ∨
      (columnCell C j ∉ S ∧ u = true)} i
  have hs : i ∈ seen ↔ columnCell C i ∈ S := mem_seenCols C F G hG ρ i
  by_cases hi : i ∈ E
  · obtain ⟨hf,hg⟩ := (mem_redrawCols C F G i).mp hi
    by_cases hm : columnCell C i ∈ S <;>
      simp [E,fillFree,hs,ha,show i ∈ redrawCols C F G from hi,
        binaryActivation,bitActivation,mem_restoredCols,hg,hm]
  · have hm : columnCell C i ∈ S := hs.mp (Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩))
    change i ∉ redrawCols C F G at hi
    have hfg := mt (mem_redrawCols C F G i).mpr hi
    by_cases hf : columnCell C i ∈ F
    · simp [E,hi,binaryActivation,bitActivation,mem_restoredCols,ha,hm,fixedCols,hf]
    · have hg : columnCell C i ∈ G := by by_contra h; exact hfg ⟨hf,h⟩
      simp [E,hi,binaryActivation,bitActivation,mem_restoredCols,ha,hm,fixedCols,hf,hg]

theorem restored_counts_match (hG : G.Nonempty) (ρ : ℕ) (v : oddCellSet C → Bool)
    (a' : CellIndex d → Bool) (b : StarPatterns d) (t : ℝ)
    (ha : ∀ i, a' (columnCell C i) = if i ∈ redrawCols C F G then v i else a (columnCell C i)) :
    let E := redrawCols C F G
    let seen := seenCols C F G hG ρ
    let B := starIncidence (oddCellSet C) b
    let J := restoredCols C F G a
    let R := B.submatrix id (fun i : J => i.val)
    let count := fun u : Bool => restoredBitCount B R t
      (fun i => if i ∈ E then fillFree seen v u i else fixedCols C F a i)
    count true = count false → countsMatch C b (parentIntermediateFrozen F G ρ) a' t := by
  intro E seen B J R count he
  have hh (u : Bool) := congrArg (fun x => strictCountAbove (evenSquare B x) t)
    (restored_assignment C F G a hG ρ v a' ha u)
  simp only [evenSquare_add,evenSquare_binary_eq_restricted_mul_transpose] at hh
  exact (show countsMatch C b (parentIntermediateFrozen F G ρ) a' t from by
    have he' := (hh true).symm.trans (he.trans (hh false))
    simpa [countsMatch,B] using he')

end
end QuantumPercolation
