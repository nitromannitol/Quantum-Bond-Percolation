import QuantumPercolation.Finite.CubeMatrix

/-! Positivity and the exact constant-function test for the finite
all-open cube with the fixed diagonal. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix
open scoped Matrix

variable {d n : ℕ}

/-- The full cube Dirichlet form is positive definite. Boundary
deficits and internal edge differences force a zero-energy vector
to vanish along every axis path. -/
theorem cubeHamiltonian_quadratic_pos (hd : 0 < d)
    (v : CubeIndex d n → ℝ) (hv : v ≠ 0) :
    0 < (cubeHamiltonian d n).toQuadraticForm' v := by
  let K := cubeAdjacency d n
  let a : CubeIndex d n → ℝ := fun x => (2 * (d : ℝ) - ∑ y, K x y) * (v x)^2
  let b : CubeIndex d n → CubeIndex d n → ℝ := fun x y => K x y * (v x - v y)^2
  have ha (x : CubeIndex d n) : 0 ≤ a x :=
    mul_nonneg (sub_nonneg.mpr (cubeAdjacency_row_sum_le x)) (sq_nonneg _)
  have hb (x y : CubeIndex d n) : 0 ≤ b x y :=
    mul_nonneg (cubeAdjacency_nonneg x y) (sq_nonneg _)
  have hform : (cubeHamiltonian d n).toQuadraticForm' v =
      ∑ x, a x + (∑ x, ∑ y, b x y)/2 := by
    exact diagonal_deficit_form K (cubeAdjacency_transpose d n) _ v
  rw [hform]
  by_contra! h
  have hsa : 0 ≤ ∑ x, a x := Finset.sum_nonneg fun x _ => ha x
  have hsb : 0 ≤ ∑ x, ∑ y, b x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hb x y
  have hza : ∑ x, a x = 0 := by linarith
  have hzb : ∑ x, ∑ y, b x y = 0 := by linarith
  have hzeroA (x : CubeIndex d n) : a x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => ha x)).mp hza x (Finset.mem_univ x)
  have hzeroB (x y : CubeIndex d n) : b x y = 0 := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => Finset.sum_nonneg fun y _ => hb x y)).mp hzb x (Finset.mem_univ x)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hb x y)).mp hrow y (Finset.mem_univ y)
  let i : Fin d := ⟨0, hd⟩
  have hboundary (x : CubeIndex d n) (hx : (x i).val = 0) : v x = 0 := by
    have hp := sub_pos.mpr (cubeAdjacency_row_sum_lt_of_initial x i hx)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (hzeroA x)).resolve_left hp.ne')
  have hneighbor (x y : CubeIndex d n) (hxy : cubeSite x - unit i = cubeSite y) : v x = v y := by
    have hp : 0 < K x y := zero_lt_one.trans_le (cubeAdjacency_ge_one_of_step (Or.inr hxy))
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (hzeroB x y)).resolve_left hp.ne'))
  have hall (k : ℕ) : ∀ x : CubeIndex d n, (x i).val = k → v x = 0 := by
    induction k with
    | zero => exact hboundary
    | succ k ih =>
      intro x hx
      obtain ⟨y, hy⟩ := (cubeSite_sub_unit_mem_range x i).mpr (by omega)
      have hycoord := congrFun hy i
      simp [cubeSite, unit] at hycoord
      have hky : (y i).val = k := by omega
      exact (hneighbor x y hy.symm).trans (ih y hky)
  apply hv
  funext x
  exact hall _ x rfl

private theorem sum_coordinate_indicator (i : Fin d) (a : Fin n) :
    ∑ x : CubeIndex d n, (if x i = a then (1 : ℝ) else 0) = (n : ℝ)^(d-1) := by
  classical
  have hc := Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset (Fin n)) i
    (Finset.mem_univ a)
  rw [Finset.sum_boole]
  exact_mod_cast (show (Finset.univ.filter (fun x : CubeIndex d n => x i = a)).card = n^(d-1) by
    simpa using hc)

/-- The all-ones trial vector sees precisely the outgoing faces of
the cube, with two sets of n^(d-1) sites per coordinate. -/
theorem cubeHamiltonian_constant_quadratic (hn : 0 < n) :
    (cubeHamiltonian d n).toQuadraticForm' (fun _ => 1) =
      2 * (d : ℝ) * (n : ℝ)^(d-1) := by
  classical
  let lo : Fin n := ⟨0, hn⟩
  let hi : Fin n := ⟨n-1, by omega⟩
  have hdef (x : CubeIndex d n) : (2 * (d : ℝ) - ∑ y, cubeAdjacency d n x y) =
      ∑ i : Fin d, ((if x i = lo then 1 else 0) + (if x i = hi then 1 else 0)) := by
    rw [cubeAdjacency_row_sum, show 2 * (d : ℝ) = ∑ _i : Fin d, (2 : ℝ) by simp [mul_comm],
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hl : x i = lo ↔ (x i).val = 0 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have hh : x i = hi ↔ (x i).val + 1 = n := by
      constructor
      · intro h
        have := congrArg Fin.val h
        dsimp [hi] at this
        omega
      · intro h
        apply Fin.ext
        dsimp [hi]
        omega
    rw [if_congr hl rfl rfl, if_congr hh rfl rfl]
    have := (x i).isLt
    split_ifs <;> norm_num <;> omega
  rw [cubeHamiltonian, diagonal_deficit_form _ (cubeAdjacency_transpose d n)]
  simp only [one_pow, mul_one, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Finset.sum_const_zero, zero_div, add_zero, hdef]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, sum_coordinate_indicator]
  simp
  ring

end QuantumPercolation.Finite
