import QuantumPercolation.LocalRecord

/-! The free subset, the exceptional subset, and count failures are finite-record events. -/

namespace QuantumPercolation
open LatticeProb Finite
noncomputable section
variable {d : ℕ} (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ)

def frozenCells (w : CellSample d) :=
  activationFrozenStage L m z (fun i => (w i).2) (fun i => (w i).1) n

def badCells (w : CellSample d) :=
  activationBadSites L m z (fun i => (w i).2) (fun i => (w i).1) n

def redrawCells (C : Finset (CellIndex d)) (w : CellSample d) :=
  exceptionalSites C ((frozenCells L m z n w ∪ badCells L m z n w)ᶜ)

variable (hpos : ∀ i, 1 ≤ L i) (hscale : ∀ i, 2*L i ≤ L (i+1))
include hpos hscale

theorem record_near (w w' : CellSample d) (x : CellIndex d)
    (he : ∀ y, cellDist x y ≤ 1100*L n → w y = w' y) :
    (x ∈ frozenCells L m z n w ↔ x ∈ frozenCells L m z n w') ∧
    (x ∈ badCells L m z n w ↔ x ∈ badCells L m z n w') ∧ w x = w' x := by
  refine ⟨activationFrozenStage_mem_congr_near L m z hpos hscale _ _ _ _ n x ?_,
    activationBadSites_mem_congr_near L m z hpos hscale _ _ _ _ n x ?_, he x (by simp)⟩
  · intro y hy
    simp [he y (by omega)]
  · intro y hy
    simp [he y hy]

theorem measurable_redrawCells (C S : Finset (CellIndex d)) :
    MeasurableSet {w | redrawCells L m z n C w = S} := by
  apply measurable_local_record C (hpos n)
  intro w w' he
  have heq : redrawCells L m z n C w = redrawCells L m z n C w' := by
    ext i
    simp only [redrawCells,mem_exceptionalSites,Set.mem_compl_iff,Set.mem_union]
    by_cases hi : i ∈ C
    · obtain ⟨hf,hb,_⟩ := record_near L m z n hpos hscale w w' i (he i hi)
      rw [hf,hb]
    simp [hi]
  exact iff_of_eq (congrArg (· = S) heq)

theorem measurable_countFailure (s : ℕ) (c : Site d) (t : ℝ) :
    MeasurableSet (countFailure L m z n s c t) := by
  let C := cellBox c s
  let D := parentPlusBox c s (L (n+1))
  apply measurable_local_record (C ∪ D) (hpos n)
  intro w w' he
  have h (i) (hi : i ∈ C) := record_near L m z n hpos hscale w w' i
    (he i (Finset.mem_union_left D hi))
  have hg : exceptionalSites C (badCells L m z n w) = exceptionalSites C (badCells L m z n w') := by
    ext i
    simp only [mem_exceptionalSites]
    by_cases hi : i ∈ C
    · rw [(h i hi).2.1]
    simp [hi]
  have hr : badCells L m z n w ∩ (D : Set (CellIndex d)) =
      badCells L m z n w' ∩ (D : Set (CellIndex d)) := by
    ext i
    by_cases hi : i ∈ D
    · have hb := (record_near L m z n hpos hscale w w' i
        (he i (Finset.mem_union_right C hi))).2.1
      simp only [Set.mem_inter_iff,hb]
    simp [hi]
  let G := exceptionalSites C (badCells L m z n w')
  have hc := countsMatch_congr C
    (b := fun i => (w ((cellEquiv d).symm i)).2)
    (b' := fun i => (w' ((cellEquiv d).symm i)).2)
    (F := parentIntermediateFrozen (frozenCells L m z n w) G (L n^(d+1)))
    (F' := parentIntermediateFrozen (frozenCells L m z n w') G (L n^(d+1)))
    (a := fun i => (w i).1) (a' := fun i => (w' i).1) t (by
      intro i hi
      obtain ⟨hf,_,hv⟩ := h i hi
      simp [parentIntermediateFrozen,hf,hv])
  simp only [countFailure,notReady,Set.mem_setOf_eq]
  unfold badCells D at hr
  unfold badCells C at hg
  unfold G badCells C frozenCells at hc
  rw [hr,hg,hc]

end
end QuantumPercolation
