import QuantumPercolation.CountRecord
import QuantumPercolation.AdaptiveRefresh

/-! Stability under resampling exactly the free nonexceptional sites of a parent. -/

namespace QuantumPercolation
open MeasureTheory
variable {d : ℕ} (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ)
  (C : Finset (CellIndex d)) (w : CellSample d) (v : CellIndex d → Bool)

theorem refreshed_records :
    let w' := refreshBits (redrawCells L m z n C w) w v
    frozenCells L m z n w' = frozenCells L m z n w ∧
      badCells L m z n w' = badCells L m z n w := by
  classical
  intro w'
  let b := fun i => (w i).2
  let a := fun i => (w i).1
  let a' := fun i => (w' i).1
  have he : frozenRecord (frozenCells L m z n w') a' = frozenRecord (frozenCells L m z n w) a := by
    apply (activationFrozenStage_record_eq_iff L m z b a a' n).mpr
    intro i hi
    have hn : i ∉ redrawCells L m z n C w :=
      fun h => (mem_exceptionalSites.mp h).2 (Or.inl hi)
    simp [a',a,w',refreshBits,hn]
  constructor
  · ext i
    have hi := congrFun he i
    by_cases h : i ∈ frozenCells L m z n w' <;> by_cases h' : i ∈ frozenCells L m z n w <;>
      simp [h,h',frozenRecord] at hi ⊢
  · have hf : failedActivationTest b (L n) z (m n) (frozenCells L m z n w') a' =
        failedActivationTest b (L n) z (m n) (frozenCells L m z n w) a := by
      funext Q
      exact propext (failedActivationTest_congr _ _ _ _ fun i _ => ⟨rfl,congrFun he i⟩)
    exact congrArg (badSiteUnion (scaleChildBox (L n))) hf

theorem redrawCells_stable :
    redrawCells L m z n C (refreshBits (redrawCells L m z n C w) w v) =
      redrawCells L m z n C w := by
  obtain ⟨hf,hb⟩ := refreshed_records L m z n C w v
  unfold redrawCells at *
  rw [hf,hb]

end QuantumPercolation
