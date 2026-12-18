import QuantumPercolation.StageEvents

/-! Joint measurability of events determined by parent records. -/

namespace QuantumPercolation
open LatticeProb Finite
variable {d : ℕ}

theorem measurable_local_record (C : Finset (CellIndex d)) {h : ℕ} (hh : 1 ≤ h)
    (E : Set (CellSample d))
    (hl : ∀ w w', (∀ x ∈ C, ∀ y, cellDist x y ≤ 1100*h → w y = w' y) →
      (w ∈ E ↔ w' ∈ E)) : MeasurableSet E := by
  classical
  let S := C.biUnion fun x => cellBall x (1100*h)
  have he : E = S.restrict ⁻¹' (S.restrict '' E) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro w ⟨w',hw',he⟩
    apply (hl w' w ?_).mp hw'
    intro x hx y hy
    have hm : y ∈ S :=
      Finset.mem_biUnion.mpr ⟨x,hx,(mem_cellBall (by omega : 1 ≤ 1100*h)).mpr hy⟩
    exact congrFun he ⟨y,hm⟩
  rw [he]
  exact (Finset.measurable_restrict S) (Set.toFinite _).measurableSet

theorem countsMatch_congr (C : Finset (CellIndex d)) {b b' : StarPatterns d}
    {F F' : Set (CellIndex d)} {a a' : CellIndex d → Bool} (t : ℝ)
    (h : ∀ i ∈ C, ((i ∈ F ↔ i ∈ F') ∧ a i = a' i ∧
      b (cellEquiv d i) = b' (cellEquiv d i))) :
    countsMatch C b F a t ↔ countsMatch C b' F' a' t := by
  let Q := oddCellSet C
  have he (i : Q) := h _ (mem_oddCellSet_iff.mp i.property)
  have ho : testOccupied C F a = testOccupied C F' a' := by
    ext i
    simp only [testOccupied,Set.mem_setOf_eq,(he i).1,(he i).2.1]
  have hf : testFree C F = testFree C F' := by
    ext i
    exact not_congr (he i).1
  have hb : starIncidence Q b = starIncidence Q b' := by
    ext x i
    have hh : b i.val = b' i.val := by simpa using (he i).2.2
    simp only [starIncidence_apply,hh]
  unfold countsMatch
  unfold Q at hb
  rw [ho,hf,hb]

end QuantumPercolation
