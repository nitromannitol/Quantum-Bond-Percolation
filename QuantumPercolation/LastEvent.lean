import QuantumPercolation.StretchedSeries

/-! Measurable radius of the last event, with a deterministic lower bound. -/

namespace QuantumPercolation
open Filter MeasureTheory Set
noncomputable section
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] (A : ℕ → Set Ω) (L : ℕ)

def eventIndex (n : ℕ) (ω : Ω) : ℕ := if ω ∈ A n then n else 0

def lastEvent (ω : Ω) : ℕ := max L (⨆ n, eventIndex A n ω)

theorem measurable_lastEvent (hA : ∀ n, MeasurableSet (A n)) :
    Measurable (lastEvent A L) := by
  apply measurable_const.max
  exact Measurable.iSup fun n => measurable_const.piecewise (hA n) measurable_const

omit [MeasurableSpace Ω] in
theorem lastEvent_cases (ω : Ω) :
    lastEvent A L ω = L ∨ ω ∈ A (lastEvent A L ω) := by
  by_cases h : (⨆ n, eventIndex A n ω) ≤ L
  · exact Or.inl (max_eq_left h)
  right
  have hb : BddAbove (range (fun n => eventIndex A n ω)) := by
    by_contra hn
    exact h ((Nat.iSup_of_not_bddAbove hn).trans_le (Nat.zero_le _))
  obtain ⟨i,hi⟩ := Nat.sSup_mem (range_nonempty _) hb
  change eventIndex A i ω = ⨆ n, eventIndex A n ω at hi
  rw [lastEvent, max_eq_right (not_le.mp h).le, ← hi]
  rw [← hi,eventIndex] at h
  unfold eventIndex
  split
  · assumption
  · simp_all

omit [MeasurableSpace Ω] in
theorem beyond_lastEvent {ω : Ω} (h : ∀ᶠ n in atTop, ω ∉ A n)
    {n : ℕ} (hn : lastEvent A L ω < n) : ω ∉ A n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hb : BddAbove (range (fun i => eventIndex A i ω)) := by
    refine ⟨N,?_⟩
    rintro _ ⟨i,rfl⟩
    change eventIndex A i ω ≤ N
    unfold eventIndex
    split
    · exact le_of_not_ge fun hi => hN i hi (by assumption)
    · exact Nat.zero_le _
  intro ha
  have he : eventIndex A n ω ≤ lastEvent A L ω :=
    le_trans (le_ciSup hb n) (le_max_right _ _)
  rw [eventIndex, if_pos ha] at he
  exact hn.not_ge he

end
end QuantumPercolation
