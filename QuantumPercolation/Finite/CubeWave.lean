import QuantumPercolation.Component
import QuantumPercolation.Finite.CubeMatrix

/-! Exact signed-neighbor coefficients and finitely supported waves
on the actual lattice. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix
open scoped Classical

variable {d n : ℕ}

/-- Signed unit steps at any lattice vertex. -/
def signedNeighbor (x : Site d) (k : Fin d × Bool) : Site d :=
  if k.2 then x + unit k.1 else x - unit k.1

theorem signedNeighbor_injective (x : Site d) : Function.Injective (signedNeighbor x) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hc := congrFun h i
  by_cases hij : i = j
  · subst j
    cases s <;> cases t <;> simp [signedNeighbor, unit] at hc ⊢ <;> omega
  · exfalso
    cases s <;> cases t <;> simp [signedNeighbor, unit, hij] at hc

/-- The actual bond belonging to the signed step is open. -/
def signedBondOpen (ω : Config d) (x : Site d) (k : Fin d × Bool) : Bool :=
  if k.2 then ω (x,k.1) else ω (x - unit k.1,k.1)

theorem lattice_adj_iff_signedNeighbor (x y : Site d) :
    (lattice d).Adj x y ↔ ∃ k : Fin d × Bool, signedNeighbor x k = y := by
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨(i, true), by simp [signedNeighbor, h]⟩
    · exact ⟨(i, false), by simp [signedNeighbor, h]⟩
  · rintro ⟨⟨i, k⟩, h⟩
    cases k
    · exact ⟨i, Or.inr (by simpa [signedNeighbor, sub_eq_iff_eq_add] using h)⟩
    · exact ⟨i, Or.inl (by simpa [signedNeighbor] using h.symm)⟩

theorem openGraph_adj_iff_signedNeighbor (ω : Config d) (x y : Site d) :
    (openGraph ω).Adj x y ↔ ∃ k : Fin d × Bool,
      signedNeighbor x k = y ∧ signedBondOpen ω x k = true := by
  constructor
  · rintro ⟨i, ⟨h, ho⟩ | ⟨h, ho⟩⟩
    · exact ⟨(i, true), by simp [signedNeighbor, h, signedBondOpen, ho]⟩
    · have he : x - unit i = y := by rw [h, add_sub_cancel_right]
      exact ⟨(i, false), by simp [signedNeighbor, signedBondOpen, he, ho]⟩
  · rintro ⟨⟨i, k⟩, h, ho⟩
    cases k
    · have he : x - unit i = y := h
      exact ⟨i, Or.inr ⟨sub_eq_iff_eq_add.mp he, by simpa [signedBondOpen, he] using ho⟩⟩
    · exact ⟨i, Or.inl ⟨h.symm, ho⟩⟩

private theorem sum_direction_indicator {R : Type*} [AddCommMonoidWithOne R]
    (p : Fin d × Bool → Prop) [DecidablePred p]
    (hs : ∀ i j, p i → p j → i = j) :
    ∑ k, (if p k then (1 : R) else 0) = if ∃ k, p k then 1 else 0 := by
  classical
  by_cases h : ∃ k, p k
  · obtain ⟨k, hk⟩ := h
    rw [if_pos ⟨k, hk⟩, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · exact if_pos hk
    · intro j _ hj
      exact if_neg fun h => hj (hs j k h hk)
  · simp [show ∀ k, ¬p k from fun k hk => h ⟨k, hk⟩]

/-- The all-open cube matrix is the graph adjacency on its internal
lattice sites. -/
theorem cubeAdjacency_eq_indicator (x y : CubeIndex d n) :
    cubeAdjacency d n x y =
      if (lattice d).Adj (cubeSite x) (cubeSite y) then 1 else 0 := by
  classical
  have he : cubeAdjacency d n x y = ∑ k : Fin d × Bool,
      if signedNeighbor (cubeSite x) k = cubeSite y then (1 : ℝ) else 0 := by
    rw [cubeAdjacency_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
      Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
    rfl
  rw [he, sum_direction_indicator (fun k => signedNeighbor (cubeSite x) k = cubeSite y)
    (fun _ _ h h' => signedNeighbor_injective (cubeSite x) (h.trans h'.symm))]
  exact if_congr (lattice_adj_iff_signedNeighbor _ _).symm rfl rfl

theorem cube_delta_apply (x y : Site d) :
    delta y x = if x = y then (1 : ℂ) else 0 := by
  by_cases h : x = y
  · subst x
    simp [delta]
  · rw [if_neg h, delta, lp.single_apply_ne _ _ _ h]

/-- A delta column of the actual adjacency operator is exactly the
indicator of an open bond, never counted twice. -/
theorem adjacency_delta_eq_indicator (ω : Config d) (x y : Site d) :
    adjacency ω (delta y) x = if (openGraph ω).Adj x y then (1 : ℂ) else 0 := by
  classical
  have he : adjacency ω (delta y) x = ∑ k : Fin d × Bool,
      if signedNeighbor x k = y ∧ signedBondOpen ω x k = true then (1 : ℂ) else 0 := by
    rw [adjacency, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
      Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton]
    simp only [signedNeighbor, signedBondOpen, Bool.false_eq_true, if_false,
      if_true, cube_delta_apply]
    congr 1 <;> split_ifs <;> simp_all
    all_goals grind
  rw [he, sum_direction_indicator
    (fun k => signedNeighbor x k = y ∧ signedBondOpen ω x k = true)
    (fun _ _ h h' => signedNeighbor_injective x (h.1.trans h'.1.symm))]
  exact if_congr (openGraph_adj_iff_signedNeighbor ω x y).symm rfl rfl

/-- The finite cube vector, extended by zero to the original
complex ℓ² lattice. -/
noncomputable def embeddedCubeWave (e : CubeIndex d n ↪ Site d) (v : CubeIndex d n → ℝ) :
    Waves (Site d) := ∑ i, (v i : ℂ) • delta (e i)

theorem embeddedCubeWave_at (e : CubeIndex d n ↪ Site d) (v : CubeIndex d n → ℝ)
    (i : CubeIndex d n) : embeddedCubeWave e v (e i) = v i := by
  classical
  rw [embeddedCubeWave, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, delta, lp.single_apply_self, mul_one]
  · intro j _ hj
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, delta,
      lp.single_apply_ne _ _ _ (fun h => hj (e.injective h.symm)), mul_zero]

theorem embeddedCubeWave_outside (e : CubeIndex d n ↪ Site d) (v : CubeIndex d n → ℝ)
    {x : Site d} (hx : x ∉ Set.range e) : embeddedCubeWave e v x = 0 := by
  classical
  rw [embeddedCubeWave, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, delta,
    lp.single_apply_ne _ _ _ (fun h => hx ⟨j, h.symm⟩), mul_zero]

/-- The finitely supported wave interacts with the actual graph
through precisely the incident bond indicators. -/
theorem adjacency_embeddedCubeWave (ω : Config d) (e : CubeIndex d n ↪ Site d)
    (v : CubeIndex d n → ℝ) (x : Site d) :
    adjacency ω (embeddedCubeWave e v) x =
      ∑ i, (v i : ℂ) * (if (openGraph ω).Adj x (e i) then 1 else 0) := by
  classical
  rw [← adjacencyOp_apply, embeddedCubeWave, map_sum, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, adjacencyOp_apply,
    adjacency_delta_eq_indicator]

end QuantumPercolation.Finite
