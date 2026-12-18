import QuantumPercolation.GraphEvents

/-! Critical probability using the origin event. X1 is used only above this threshold. -/
namespace QuantumPercolation
open MeasureTheory LatticeProb
variable {d : ℕ} {p : unitInterval}

noncomputable def criticalProbability (d : ℕ) : unitInterval :=
  sSup {p | bondLaw d p {ω | (cluster ω 0).Infinite} = 0}

theorem origin_infinite_pos (hp : criticalProbability d < p) :
    0 < bondLaw d p {ω | (cluster ω 0).Infinite} := by
  by_contra! h
  exact hp.not_ge (le_sSup (s := {q | bondLaw d q {ω | (cluster ω 0).Infinite} = 0})
    (show p ∈ _ from nonpos_iff_eq_zero.mp h))

theorem supercritical_pos (hp : criticalProbability d < p) : 0 < (p:ℝ) :=
  (criticalProbability d).2.1.trans_lt hp

def UniqueInfinite (ω : Config d) : Prop :=
  ∃ a : Site d, (cluster ω a).Infinite ∧
    ∀ b : Site d, (cluster ω b).Infinite → cluster ω b = cluster ω a

/-- X1 in the zero-or-one form of Grimmett's uniqueness theorem. -/
def UniquenessInput (d : ℕ) (p : unitInterval) : Prop :=
  (∀ᵐ ω ∂bondLaw d p, ∀ a : Site d, (cluster ω a).Finite) ∨
    (∀ᵐ ω ∂bondLaw d p, UniqueInfinite ω)

theorem ae_unique_infinite (hp : criticalProbability d < p) (hu : UniquenessInput d p) :
    ∀ᵐ ω ∂bondLaw d p, UniqueInfinite ω := by
  rcases hu with hu|hu
  · have hn : ∀ᵐ ω ∂bondLaw d p, (cluster ω 0).Finite := hu.mono fun ω h => h 0
    exact ((origin_infinite_pos hp).ne' (ae_iff.mp hn)).elim
  exact hu

end QuantumPercolation
