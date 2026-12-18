import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! Maximum absolute coordinate with the empty maximum set to zero. -/

namespace QuantumPercolation
noncomputable section
variable {ι : Type*} {S R : Finset ι} {v u : ι → ℝ} {c : ℝ}

def fieldMax (S : Finset ι) (v : ι → ℝ) : ℝ := by
  classical
  exact if h : S.Nonempty then S.sup' h (fun i => |v i|) else 0

theorem le_fieldMax (v : ι → ℝ) {i : ι} (hi : i ∈ S) : |v i| ≤ fieldMax S v := by
  rw [fieldMax,dif_pos (show S.Nonempty from ⟨i,hi⟩)]
  exact Finset.le_sup' (fun i => |v i|) hi

theorem fieldMax_nonneg (S : Finset ι) (v : ι → ℝ) : 0 ≤ fieldMax S v := by
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi⟩ := hs
    exact (abs_nonneg _).trans (le_fieldMax v hi)
  · simp [fieldMax,hs]

theorem fieldMax_le (hc : 0 ≤ c) (h : ∀ i ∈ S, |v i| ≤ c) : fieldMax S v ≤ c := by
  unfold fieldMax
  split
  · rw [Finset.sup'_le_iff]; exact h
  · exact hc

theorem fieldMax_attained (h : 0 < fieldMax S v) : ∃ i ∈ S, fieldMax S v = |v i| := by
  unfold fieldMax at *
  split
  · exact Finset.exists_mem_eq_sup' _ _
  · split at h <;> first | contradiction | exact False.elim (lt_irrefl _ h)

theorem fieldMax_mono (v : ι → ℝ) (h : S ⊆ R) : fieldMax S v ≤ fieldMax R v :=
  fieldMax_le (fieldMax_nonneg _ _) (fun _ hi => le_fieldMax v (h hi))

theorem fieldMax_union [DecidableEq ι] (S R : Finset ι) (v : ι → ℝ) :
    fieldMax (S ∪ R) v = max (fieldMax S v) (fieldMax R v) := by
  apply le_antisymm
  · refine fieldMax_le ((fieldMax_nonneg S v).trans (le_max_left _ _)) ?_
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (le_fieldMax _ hi).trans (le_max_left _ _)
    · exact (le_fieldMax _ hi).trans (le_max_right _ _)
  · exact max_le (fieldMax_mono _ Finset.subset_union_left) (fieldMax_mono _ Finset.subset_union_right)

theorem fieldMax_le_add_of_sub (hc : 0 ≤ c) (h : ∀ i ∈ S, |u i - v i| ≤ c) :
    fieldMax S u ≤ fieldMax S v + c := by
  apply fieldMax_le (add_nonneg (fieldMax_nonneg _ _) hc)
  intro i hi
  calc
    _ = |v i + (u i - v i)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (le_fieldMax v hi) (h i hi))

end
end QuantumPercolation
