import QuantumPercolation.BoxPairs

/-! At a fixed distance, test every possible partner of the center. -/

namespace QuantumPercolation
open MeasureTheory Set
noncomputable section
variable {d : ℕ} (x : CellIndex d) (a b m : ℝ)

def shell (s : ℕ) := (cellBall x s).filter (fun y => cellDist x y = s)

def badPair (s : ℕ) (y : CellIndex d) : Set (Config d) :=
  {ω | (badBox ω x a b m s ∩ badBox ω y a b m s).Nonempty}

def badShell (s : ℕ) : Set (Config d) := ⋃ y ∈ shell x s, badPair x a b m s y

theorem measurable_badPair (s : ℕ) (y : CellIndex d) :
    MeasurableSet (badPair x a b m s y) := by
  by_cases hs : 0 < s
  · let F (z : CellIndex d) := bondBoxRecord (Finite.oddCellSet (centerBox z s))
    let G (z : CellIndex d) (w : Finite.oddCellSet (centerBox z s) → Star d) :=
      polynomialBad a b (recordPolynomial (centerBox z s) ⟨z,center_mem z hs⟩ (boxThreshold m s) w)
    let B : Set ((Finite.oddCellSet (centerBox x s) → Star d) × (Finite.oddCellSet (centerBox y s) → Star d)) :=
      {w | (G x w.1 ∩ G y w.2).Nonempty}
    have hB : MeasurableSet B := (Set.to_countable _).measurableSet
    have h : Measurable (fun ω => (F x ω,F y ω)) :=
      (measurable_bondBoxRecord _).prodMk (measurable_bondBoxRecord _)
    simpa only [badPair,badBox,dif_pos hs,B,F,G,Set.preimage_setOf_eq,polynomial_of_record]
      using h hB
  · simp [badPair,badBox,hs]

theorem measurable_badShell (s : ℕ) : MeasurableSet (badShell x a b m s) :=
  MeasurableSet.biUnion (shell x s).countable_toSet (fun y _ => measurable_badPair x a b m s y)

theorem disjoint_of_not_badShell {s : ℕ} (hs : 1 ≤ s) (y : CellIndex d)
    (hy : cellDist x y = s) {ω : Config d} (h : ω ∉ badShell x a b m s) :
    Disjoint (badBox ω x a b m s) (badBox ω y a b m s) := by
  have hy' : y ∈ shell x s := Finset.mem_filter.mpr ⟨(mem_cellBall hs).mpr hy.le,hy⟩
  exact Set.disjoint_left.mpr fun z hz hz' =>
    h (Set.mem_biUnion hy' (show ω ∈ badPair x a b m s y from ⟨z,hz,hz'⟩))

def shellCost (d s : ℕ) := (2^(d-1) * (2*s+1)^d) * (2 * (2 * (2^(d-1) * s^d) + 1))

theorem prob_badShell_le (p : unitInterval) (hd : 0 < d) {s : ℕ} (hs : 2 ≤ s)
    {ε : ℝ} (hε : 0 ≤ ε) (hfix : ∀ w : CellIndex d, ∀ t ∈ Icc a b,
      (bondLaw d p).real {ω | t ∈ badBox ω w a b m s} ≤ ε) :
    (bondLaw d p).real (badShell x a b m s) ≤ shellCost d s * ε := by
  let C := 2 * ((2 * (2^(d-1) * s^d) : ℕ) + 1 : ℝ) * ε
  have hc : 0 ≤ C := by unfold C; positivity
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ shell x s, C := Finset.sum_le_sum fun y hy =>
      centered_pair_bound p hd hs x y (Finset.mem_filter.mp hy).2.ge hε hfix
    _ ≤ ((cellBall x s).card : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hc
    _ = _ := by
      rw [card_cellBall x s hd (by omega)]
      unfold shellCost C
      push_cast
      ring

end
end QuantumPercolation
