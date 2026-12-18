import QuantumPercolation.ShellSeries

/-! Simultaneous almost sure cell multiplier bound beyond the random radii. -/

namespace QuantumPercolation
open Filter MeasureTheory Set
variable {d : ℕ} (p : unitInterval) {a b m : ℝ} {L : ℕ}

theorem ae_disjoint_beyond (hd : 0 < d) (hL : 2 ≤ L)
    (hfix : ∀ s : ℕ, L ≤ s → ∀ w : CellIndex d, ∀ t ∈ Icc a b,
      (bondLaw d p).real {ω | t ∈ badBox ω w a b m s} ≤ Real.exp (-((s : ℝ)^stretch d))) :
    ∀ᵐ ω ∂bondLaw d p, ∀ x y : CellIndex d, cellRadius x a b m L ω < cellDist x y →
      Disjoint (badBox ω x a b m (cellDist x y)) (badBox ω y a b m (cellDist x y)) := by
  apply ae_all_iff.mpr
  intro x
  have hs : Summable fun s : ℕ => (shellCost d s : ℝ) * Real.exp (-((s : ℝ)^stretch d)) := by
    simpa using summable_shell_cost hd zero_lt_one
  filter_upwards [ae_exclude_of_real_summable (shellEvent x a b m L) hs
    (Eventually.of_forall (shellEvent_prob p hd hL hfix x))] with ω hω
  intro y hy
  have hle : L ≤ cellDist x y := (le_max_left _ _).trans hy.le
  have hn := beyond_lastEvent _ _ hω hy
  rw [shellEvent, if_pos hle] at hn
  exact disjoint_of_not_badShell _ _ _ _ (by omega : 1 ≤ cellDist x y) y rfl hn

theorem ae_cell_decay (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ L : ℕ in atTop, ∀ a b : ℝ,
      (∀ s : ℕ, L ≤ s → ∀ w : CellIndex d, ∀ t ∈ Icc a b,
        (bondLaw d p).real {ω | t ∈ badBox ω w a b m s} ≤ Real.exp (-((s : ℝ)^stretch d))) →
      ∀ᵐ ω ∂bondLaw d p, ∀ (S : Resolution (cellOperator ω)) (x y : CellIndex d),
        cellRadius x a b m L ω < cellDist x y →
        S.envelope (Icc a b) x y ≤ Real.exp (-(m/8) * cellDist x y) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (centered_estimate hd hm)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with L hN' hL
  intro a b hfix
  filter_upwards [ae_disjoint_beyond p hd hL hfix] with ω hω
  intro S x y hy
  have hle : L ≤ cellDist x y := (le_max_left _ _).trans hy.le
  exact hN _ (hN'.trans hle) ω S x y a b le_rfl (hω x y hy)

end QuantumPercolation
