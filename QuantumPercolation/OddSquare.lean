import QuantumPercolation.Parity

/-! Pointwise odd reduction in §3.3, including solutions outside ℓ². -/

namespace QuantumPercolation
open LatticeProb Function
noncomputable section
variable {d : ℕ} (ω : Config d)

def oddPart (u : Site d → ℂ) (x : Site d) := if IsOddSite x then u x else 0

theorem adjacency_scale (c : ℂ) (u : Site d → ℂ) (x : Site d) :
    adjacency ω (fun y => c * u y) x = c * adjacency ω u x := by
  simp [adjacency, Finset.mul_sum, mul_add, mul_ite]

theorem adjacency_oddPart (u : Site d → ℂ) (x : Site d) :
    adjacency ω (oddPart u) x = if IsOddSite x then 0 else adjacency ω u x := by
  by_cases hx : IsOddSite x <;> simp [adjacency, oddPart, hx]

theorem adjacency_add (u v : Site d → ℂ) (x : Site d) :
    adjacency ω (u + v) x = adjacency ω u x + adjacency ω v x := by
  unfold adjacency
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem finite_support_adjacency {u : Site d → ℂ} (hu : (support u).Finite) :
    (support (adjacency ω u)).Finite := by
  refine (Set.finite_iUnion (fun i : Fin d =>
    (hu.image (fun x => x - unit i)).union (hu.image (fun x => x + unit i)))).subset ?_
  intro x hx
  by_contra h
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  have h₁ : u (x + unit i) = 0 := by
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨_, hn, add_sub_cancel_right _ _⟩⟩)
  have h₂ : u (x - unit i) = 0 := by
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨_, hn, sub_add_cancel _ _⟩⟩)
  simp [h₁, h₂]

def reconstruct (c : ℂ) (v : Site d → ℂ) :=
  v + fun y => c⁻¹ * adjacency ω v y

theorem finite_support_reconstruct (c : ℂ) {v : Site d → ℂ} (hv : (support v).Finite) :
    (support (reconstruct ω c v)).Finite := by
  refine (hv.union (finite_support_adjacency ω hv)).subset ?_
  intro x hx
  contrapose! hx
  simp only [Set.mem_union, mem_support, not_or, not_not] at hx
  simp [reconstruct, hx]

theorem odd_reduction {u : Site d → ℂ} {c : ℂ}
    (hu : ∀ x, adjacency ω u x = c * u x) (hc : c ≠ 0) :
    (∀ x, adjacency ω (adjacency ω (oddPart u)) x = c ^ 2 * oddPart u x) ∧
    reconstruct ω c (oddPart u) = u := by
  have he : adjacency ω (oddPart u) = fun x => c * (u - oddPart u) x := by
    funext x
    rw [adjacency_oddPart, hu]
    by_cases h : IsOddSite x <;> simp [oddPart, h]
  have hd (x : Site d) : adjacency ω (u - oddPart u) x = c * oddPart u x := by
    have ha := adjacency_add ω (u - oddPart u) (oddPart u) x
    simp only [sub_add_cancel, hu, he, Pi.sub_apply] at ha
    linear_combination -ha
  constructor
  · intro x
    rw [he, adjacency_scale, hd]
    ring
  · funext x
    simp [reconstruct, he, inv_mul_cancel_left₀ hc]

theorem adjacency_reconstruct {v : Site d → ℂ} {c : ℂ}
    (hv : ∀ x, adjacency ω (adjacency ω v) x = c ^ 2 * v x) (hc : c ≠ 0)
    (x : Site d) : adjacency ω (reconstruct ω c v) x = c * reconstruct ω c v x := by
  rw [reconstruct, adjacency_add, adjacency_scale, hv, Pi.add_apply]
  field_simp
  ring

theorem solution_iff (u : Site d → ℂ) (E : ℂ) :
    (∀ x, hamiltonian ω u x = E * u x) ↔
    ∀ x, adjacency ω u x = (2 * d - E) * u x := by
  apply forall_congr'
  intro x
  rw [hamiltonian, sub_mul]
  constructor <;> intro h <;> linear_combination -h

theorem solution_ext {u v : Site d → ℂ} {E : ℂ} (hc : 2 * (d : ℂ) - E ≠ 0)
    (hu : ∀ x, hamiltonian ω u x = E * u x) (hv : ∀ x, hamiltonian ω v x = E * v x)
    (h : ∀ x : OddSite d, u x = v x) : u = v := by
  have he : oddPart u = oddPart v := by
    funext x
    by_cases hx : IsOddSite x
    · simp [oddPart, hx, h ⟨x,hx⟩]
    · simp [oddPart, hx]
  exact (odd_reduction ω ((solution_iff ω u E).mp hu) hc).2.symm.trans
    (he ▸ (odd_reduction ω ((solution_iff ω v E).mp hv) hc).2 : reconstruct ω _ (oddPart u) = v)

end
end QuantumPercolation
