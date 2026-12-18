import QuantumPercolation.Model

/-! Bipartition, parity conjugation and the indexing of the independent stars. -/

namespace QuantumPercolation

open LatticeProb
variable {d : ℕ}

def IsOddSite (x : Site d) : Prop := (∑ i, x i) % 2 = 1

instance (x : Site d) : Decidable (IsOddSite x) := by
  unfold IsOddSite
  infer_instance

abbrev OddSite (d : ℕ) := {x : Site d // IsOddSite x}
abbrev EvenSite (d : ℕ) := {x : Site d // ¬IsOddSite x}

theorem sum_unit (i : Fin d) : ∑ j, unit i j = 1 := by
  simp [unit, Pi.single_apply]

@[simp] theorem odd_add_unit (x : Site d) (i : Fin d) :
    IsOddSite (x + unit i) ↔ ¬ IsOddSite x := by
  simp only [IsOddSite, Pi.add_apply, Finset.sum_add_distrib, sum_unit]
  omega

@[simp] theorem odd_sub_unit (x : Site d) (i : Fin d) :
    IsOddSite (x - unit i) ↔ ¬ IsOddSite x := by
  simp only [IsOddSite, Pi.sub_apply, Finset.sum_sub_distrib, sum_unit]
  omega

/-- A positive direction uses the odd site as lower endpoint. -/
def starBondEquiv (d : ℕ) : (OddSite d × (Fin d × Bool)) ≃ Bond d where
  toFun a := (if a.2.2 then a.1.val else a.1.val - unit a.2.1, a.2.1)
  invFun b := if h : IsOddSite b.1 then (⟨b.1, h⟩, b.2, true)
    else (⟨b.1 + unit b.2, (odd_add_unit _ _).mpr h⟩, b.2, false)
  left_inv := by
    rintro ⟨⟨x,h⟩, i, _ | _⟩ <;> simp [h]
  right_inv := by
    rintro ⟨x,i⟩
    by_cases h : IsOddSite x <;> simp [h]

def paritySign (x : Site d) : ℂ := if IsOddSite x then -1 else 1

def parity (u : Site d → ℂ) (x : Site d) : ℂ := paritySign x * u x

@[simp] theorem parity_parity (u : Site d → ℂ) : parity (parity u) = u := by
  funext x
  simp only [parity, paritySign]
  split <;> simp

@[simp] theorem norm_parity (u : Site d → ℂ) (x : Site d) :
    ‖parity u x‖ = ‖u x‖ := by
  simp only [parity, paritySign]
  split <;> simp

theorem adjacency_parity (ω : Config d) (u : Site d → ℂ) (x : Site d) :
    adjacency ω (parity u) x = -parity (adjacency ω u) x := by
  unfold adjacency parity
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : IsOddSite x <;> simp [paritySign, h]
  split_ifs <;> ring

theorem parity_conjugation (ω : Config d) (u : Site d → ℂ) (x : Site d) :
    parity (hamiltonian ω (parity u)) x = 4 * (d : ℂ) * u x - hamiltonian ω u x := by
  rw [parity, hamiltonian, adjacency_parity, hamiltonian]
  simp only [parity, paritySign]
  split <;> ring

end QuantumPercolation
