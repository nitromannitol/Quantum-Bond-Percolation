import QuantumPercolation.TestedLevel
import QuantumPercolation.MoveLevel

/-! Actual finite box traces are controlled by the test in the star coordinates. -/
namespace QuantumPercolation
open Matrix Finite
variable {d : ℕ} {C : Finset (CellIndex d)} {s : ℕ} {z m : ℝ}

theorem boxDistance_reindex (x y : C) :
    boxDistance (oddCellSet C) (oddCellEquiv C x) (oddCellEquiv C y) = cellDist x.val y.val := by
  change cellDist ((cellEquiv d).symm (cellEquiv d x.val))
    ((cellEquiv d).symm (cellEquiv d y.val)) = _
  simp

theorem tested_box_entry (F : Set (CellIndex d)) (hd : diameterBound F s)
    (a : CellIndex d → Bool) (b : StarPatterns d) (ω : Config d)
    (he : bondStars ω = activatedStars b (fun i => a ((cellEquiv d).symm i)))
    (ht : boxTest (oddCellSet C) b (testOccupied C F a) (testFree C F) s z m)
    (x : C) (j : innerBoundary C) (hfar : ⌊(s:ℝ)^(4/5:ℝ)⌋₊ < cellDist j.val x.val) :
    (z ∈ levels (boxMatrix_symmetric ω C) → boxTrace ω C x z j = 0) ∧
    |boundaryColumn (boxPoles ω C x) (boxTrace ω C x) z j| ≤
      Real.exp ((s:ℝ)^beta - m * cellDist j.val x.val) := by
  classical
  let e := oddCellEquiv C
  let y : C := ⟨j.val,((mem_innerBoundary _ _).mp j.property).1⟩
  let P := oddCellSet C
  let w := activationValues P (fun i => a ((cellEquiv d).symm i))
  let M := oddSquare (starIncidence P b) w
  let h := boxMatrix_symmetric ω C
  have heq : boxMatrix ω C = M.submatrix e e := by
    rw [boxMatrix_eq_starGram,show configStars ω = _ from
      (show configStars ω = activatedStars b (fun i => a ((cellEquiv d).symm i)) from he),
      starGram_activatedStars_eq_oddSquare]
  have hO : testOccupied C F a ⊆ (frozenCols C F : Set P) := by
    rw [coe_frozenCols]
    exact fun _ hi => hi.1
  have ha (i) : w i ∈ Set.Icc (0:ℝ) 1 := by
    unfold w activationValues
    split <;> simp
  have haO : ∀ i ∈ testOccupied C F a, w i = 1 := by
    intro i hi
    exact if_pos hi.2
  have haA : ∀ i ∉ testOccupied C F a, i ∉ testFree C F → w i = 0 := by
    intro i hi hn
    exact if_neg fun hi' => hi ⟨not_not.mp hn,hi'⟩
  have hh : ⌊(s:ℝ)^(4/5:ℝ)⌋₊ < boxDistance P (e y) (e x) := by
    rw [boxDistance_reindex]
    exact hfar
  have hu := tested_level_entry ht hO ha haO haA (diam_frozenCols C F hd) hh
    (moveLevel_eigen h e heq x) (moveLevel_sum h e x)
  have hv (t) : moveLevel h e x t (e y) = boxTrace ω C x t j := by
    change _ = (extendSites (boxInclusion C) (boxLevel ω C x t) (boxInclusion C y)).re
    rw [extendSites_apply,boxLevel,asWave_apply,Complex.ofReal_re]
    simp [moveLevel]
  have hu' := hu.2
  simp_rw [hv] at hu'
  rw [boxDistance_reindex] at hu'
  refine ⟨fun hz => (hv z).symm.trans (hu.1 hz),?_⟩
  have hs : boundaryColumn (boxPoles ω C x) (boxTrace ω C x) z j =
      ∑ t ∈ levels h, boxTrace ω C x t j / (z-t) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hn
    have hz : boxTrace ω C x t j = 0 :=
      by_contra fun hnz => hn (Finset.mem_filter.mpr ⟨ht,j,hnz⟩)
    rw [hz,zero_div]
  rw [hs]
  exact hu'

end QuantumPercolation
