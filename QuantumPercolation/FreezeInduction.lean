import QuantumPercolation.Finite.FreezeScale
import QuantumPercolation.Finite.FrozenDiameterTransport
import QuantumPercolation.Probability.ConditionalFreezeDiameter
import QuantumPercolation.TestedParent

/-! The frozen sets in the actual recursion satisfy the component bound at all stages. -/

namespace QuantumPercolation
open Filter Relation Finite
variable {d : ℕ}

theorem activationFrozenStage_succ (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ)
    (b : CellIndex d → Star d) (a : CellIndex d → Bool) (n : ℕ) :
    activationFrozenStage L m z b a (n+1) =
      nextFrozen cellDist (L (n+1)) ⌊(L (n+1):ℝ)^(13/20:ℝ)⌋₊ ((L n ^ (d+1))^16)
        (activationBadSites L m z b a n) (activationFrozenStage L m z b a n) := by
  unfold activationBadSites activationFrozenStage
  rw [frozenStage]

theorem activationFrozenStage_mono (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ)
    (b : CellIndex d → Star d) (a : CellIndex d → Bool) :
    Monotone (activationFrozenStage L m z b a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [activationFrozenStage_succ]
  exact fun _ hi => Or.inl hi

theorem eventually_frozen_diameters (hd : 2 ≤ d) :
    ∀ᶠ s : ℕ in atTop, ∀ L : ℕ → ℕ, L 0 = s → (∀ n, L n ^ scalePower d ≤ L (n+1)) →
      ∀ (m : ℕ → ℝ) (z : ℝ) (b : CellIndex d → Star d) (a : CellIndex d → Bool)
        (n : ℕ), diameterBound (activationFrozenStage L m z b a n) (L n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_frozen_diameter_arithmetic d hd)
  filter_upwards [eventually_ge_atTop k] with s hs
  intro L hL hstep m z b a n
  have hmono : Monotone L := monotone_nat_of_le_succ fun i =>
    (Nat.le_self_pow (by unfold scalePower; positivity : scalePower d ≠ 0) _).trans (hstep i)
  apply frozen_diameter_of_freezeStep cellDist_comm
  induction n with
  | zero => simp [activationFrozenStage,frozenStage]
  | succ n ih =>
    obtain ⟨hsize,hbound⟩ := hk (L n)
      (hs.trans (hL ▸ hmono (Nat.zero_le n))) (L (n+1)) (hstep n)
    rw [activationFrozenStage_succ]
    intro i j hi _ hpath
    exact (nextFrozen_connected_dist_le cellDist _ _ _ _ _ _
      cellDist_self cellDist_comm cellDist_triangle ih hsize hi hpath).trans hbound

end QuantumPercolation
