import LatticeProb.Site

/-! The operator of equation (1.1) on pointwise complex-valued functions.
Each coordinate pair (x, i) represents the unoriented bond from x to x + eᵢ.
The two appearances of each bond in the adjacency sum use the same variable. -/

namespace QuantumPercolation

open LatticeProb
variable {d : ℕ}

/-- The lower endpoint and the coordinate direction specify the bond. -/
abbrev Bond (d : ℕ) := Site d × Fin d

/-- All lattice vertices remain present, even when every incident bond is closed. -/
abbrev Config (d : ℕ) := Bond d → Bool

/-- The sum over the open bonds incident to x. -/
noncomputable def adjacency (ω : Config d) (u : Site d → ℂ) (x : Site d) : ℂ :=
  ∑ i : Fin d, ((if ω (x, i) then u (x + unit i) else 0) +
    (if ω (x - unit i, i) then u (x - unit i) else 0))

/-- The pseudo-Dirichlet Laplacian has fixed diagonal 2d. -/
noncomputable def hamiltonian (ω : Config d) (u : Site d → ℂ) (x : Site d) : ℂ :=
  2 * (d : ℂ) * u x - adjacency ω u x

theorem adjacency_of_isolated (ω : Config d) (u : Site d → ℂ) (x : Site d)
    (h : ∀ i : Fin d, ω (x, i) = false ∧ ω (x - unit i, i) = false) :
    adjacency ω u x = 0 := by
  unfold adjacency
  apply Finset.sum_eq_zero
  intro i _
  simp [(h i).1, (h i).2]

theorem hamiltonian_of_isolated (ω : Config d) (u : Site d → ℂ) (x : Site d)
    (h : ∀ i : Fin d, ω (x, i) = false ∧ ω (x - unit i, i) = false) :
    hamiltonian ω u x = 2 * (d : ℂ) * u x := by
  rw [hamiltonian, adjacency_of_isolated ω u x h, sub_zero]

end QuantumPercolation
