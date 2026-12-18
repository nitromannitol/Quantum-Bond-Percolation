import QuantumPercolation.CompactDensity
import QuantumPercolation.StretchedSeries

/-! Borel–Cantelli at one fixed energy, then only a countable
intersection over algebraic energies (§3.3). -/

namespace QuantumPercolation
open Filter MeasureTheory Set
variable {d : ℕ} {P : Measure (Config d)} [IsFiniteMeasure P] {m a b : ℝ}

theorem stretch_pos (hd : 0 < d) : 0 < stretch d := by
  unfold stretch
  positivity

theorem fixed_eventual_exclusion (hd : 0 < d) (z : ℝ)
    (hfix : ∀ x : CellIndex d, ∀ᶠ s in atTop,
      P.real {ω | z ∈ badBox ω x a b m s} ≤ Real.exp (-((s : ℝ)^stretch d))) :
    ∀ᵐ ω ∂P, ∀ x, ∀ᶠ s in atTop, z ∉ badBox ω x a b m s := by
  apply ae_all_iff.mpr
  intro x
  have hs : Summable fun s : ℕ => Real.exp (-((s : ℝ)^stretch d)) := by
    simpa using summable_stretched 0 (stretch_pos hd) zero_lt_one
  exact ae_exclude_of_real_summable (fun s => {ω | z ∈ badBox ω x a b m s}) hs (hfix x)

theorem ae_compact_density (hd : 0 < d) (hm : 0 < m)
    (hfix : ∀ z ∈ Icc a b, ∀ x : CellIndex d, ∀ᶠ s in atTop,
      P.real {ω | z ∈ badBox ω x a b m s} ≤ Real.exp (-((s : ℝ)^stretch d))) :
    ∀ᵐ ω ∂P, ∀ z ∈ Icc a b, IsAlgebraic ℚ z → ∀ _S : Resolution (cellOperator ω),
      (compactModes (cellOperator ω) z).topologicalClosure =
        Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ) := by
  have h : ∀ᵐ ω ∂P, ∀ z ∈ {t : ℝ | IsAlgebraic ℚ t}, z ∈ Icc a b →
      ∀ x, ∀ᶠ s in atTop, z ∉ badBox ω x a b m s := by
    apply (ae_ball_iff (Algebraic.countable ℚ ℝ)).mpr
    intro z _
    by_cases hz : z ∈ Icc a b
    · exact (fixed_eventual_exclusion hd z (hfix z hz)).mono fun _ h _ => h
    · simp [hz]
  exact h.mono fun ω hω z hz hza S => compact_density z ω S hd hm hz (hω z hza hz)

end QuantumPercolation
