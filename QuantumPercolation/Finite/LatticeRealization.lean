import QuantumPercolation.Finite.LatticeIncidence

/-! The finite incidence matrix realizes the actual lattice adjacency on
the odd box and every possible neighboring even row. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix
open scoped Matrix

variable {d : ℕ}

/-- The odd endpoint of a direction whose even endpoint is prescribed. -/
def oddPredecessor (y : EvenSite d) (k : Fin d × Bool) : OddSite d :=
  if k.2 then ⟨y.val - unit k.1, (odd_sub_unit y.val k.1).mpr y.property⟩
  else ⟨y.val + unit k.1, (odd_add_unit y.val k.1).mpr y.property⟩

@[simp] theorem starNeighbor_oddPredecessor (y : EvenSite d) (k : Fin d × Bool) :
    starNeighbor (oddPredecessor y k) k = y := by
  apply Subtype.ext
  obtain ⟨i, s⟩ := k
  cases s <;> simp [oddPredecessor, starNeighbor]

/-- Extend a function on the odd columns by zero on every other lattice
site. -/
noncomputable def extendOdd (Q : Finset (OddSite d)) (v : Q → ℂ) : Site d → ℂ :=
  Function.extend (fun x : Q => x.val.val) v 0

private theorem extendOdd_apply (Q : Finset (OddSite d)) (v : Q → ℂ) (x : Q) :
    extendOdd Q v x.val.val = v x :=
  Function.Injective.extend_apply
    (fun _ _ h => Subtype.ext (Subtype.ext h)) v 0 x

private theorem extendOdd_eq_zero (Q : Finset (OddSite d)) (v : Q → ℂ)
    (x : OddSite d) (hx : x ∉ Q) : extendOdd Q v x.val = 0 := by
  apply Function.extend_apply'
  rintro ⟨z, h⟩
  exact hx (show x ∈ Q from (Subtype.ext h : z.val = x) ▸ z.property)

/-- The open-bond incidence matrix as a complex matrix. -/
def configIncidence (ω : Config d) (Q : Finset (OddSite d)) :
    Matrix (evenNeighbors Q) Q ℂ :=
  (starIncidenceInt Q (configStars ω)).map (Int.castRingHom ℂ)

private theorem configIncidence_apply (ω : Config d) (Q : Finset (OddSite d))
    (y : evenNeighbors Q) (x : Q) :
    configIncidence ω Q y x = ∑ k : Fin d × Bool,
      if starNeighbor x.val k = y.val ∧ configStars ω x.val k = true then 1 else 0 := by
  simp only [configIncidence, Matrix.map_apply, starIncidenceInt, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> norm_num

private theorem sum_bool_eq (f : Bool → ℂ) : ∑ s, f s = f true + f false := by
  rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
  simp

/-- For odd rows, no boundary term is missing because every even neighbor
is a row of the incidence matrix. -/
theorem adjacency_odd_eq_configIncidence_transpose (ω : Config d) (Q : Finset (OddSite d))
    (v : Site d → ℂ) (x : Q) :
    adjacency ω v x.val.val =
      ((configIncidence ω Q).transpose *ᵥ (fun y : evenNeighbors Q => v y.val.val)) x := by
  have hsum : adjacency ω v x.val.val =
      ∑ k : Fin d × Bool, if configStars ω x.val k then v (starNeighbor x.val k).val else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_bool_eq]
    simp [adjacency, configStars, starNeighbor, starBondEquiv]
  rw [hsum]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, configIncidence_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  let y : evenNeighbors Q := ⟨starNeighbor x.val k, starNeighbor_mem_evenNeighbors x.property k⟩
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
  · cases h : configStars ω x.val k <;> simp [y] at *
  · intro z _ hz
    have hne : starNeighbor x.val k ≠ z.val := fun h => hz (Subtype.ext h.symm)
    simp [hne]

/-- At every retained even row, the lattice adjacency of the zero
extended odd function is the incidence matrix applied to that function. -/
theorem adjacency_even_eq_configIncidence (ω : Config d) (Q : Finset (OddSite d))
    (v : Q → ℂ) (y : evenNeighbors Q) :
    adjacency ω (extendOdd Q v) y.val.val = (configIncidence ω Q *ᵥ v) y := by
  have hsum : adjacency ω (extendOdd Q v) y.val.val =
      ∑ k : Fin d × Bool, if configStars ω (oddPredecessor y.val k) k then
        extendOdd Q v (oddPredecessor y.val k).val else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_bool_eq]
    simp [adjacency, configStars, oddPredecessor, starBondEquiv, add_comm]
  rw [hsum]
  simp only [Matrix.mulVec, dotProduct, configIncidence_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hx : oddPredecessor y.val k ∈ Q
  · let x : Q := ⟨oddPredecessor y.val k, hx⟩
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
    · rw [show extendOdd Q v (oddPredecessor y.val k).val = v x from extendOdd_apply Q v x]
      cases h : configStars ω (oddPredecessor y.val k) k <;> simp [x] at *
    · intro z _ hz
      have hne : starNeighbor z.val k ≠ y.val := fun h => hz
        (Subtype.ext (starNeighbor_injective_site k (h.trans (starNeighbor_oddPredecessor y.val k).symm)))
      simp [hne]
  · rw [extendOdd_eq_zero Q v _ hx]
    have hz : (if configStars ω (oddPredecessor y.val k) k then (0 : ℂ) else 0) = 0 := by split <;> rfl
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro x _
    have hne : starNeighbor x.val k ≠ y.val := fun h =>
      hx (show oddPredecessor y.val k ∈ Q from
        (starNeighbor_injective_site k (h.trans (starNeighbor_oddPredecessor y.val k).symm)) ▸ x.property)
    simp [hne]

/-- The actual odd square restricted to the odd box is the Gram matrix of
the open-bond incidence map, with all even intermediates present. -/
theorem adjacency_square_odd_eq_configIncidence (ω : Config d) (Q : Finset (OddSite d))
    (v : Q → ℂ) (x : Q) :
    adjacency ω (adjacency ω (extendOdd Q v)) x.val.val =
      (((configIncidence ω Q).transpose * configIncidence ω Q) *ᵥ v) x := by
  rw [adjacency_odd_eq_configIncidence_transpose ω Q, ← Matrix.mulVec_mulVec]
  exact congrArg (fun u => ((configIncidence ω Q).transpose *ᵥ u) x)
    (funext fun y => adjacency_even_eq_configIncidence ω Q v y)

end QuantumPercolation.Finite
