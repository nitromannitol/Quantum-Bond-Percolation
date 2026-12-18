import QuantumPercolation.Finite.InitialScale
import QuantumPercolation.Model

/-! The fixed-diagonal all-open integer lattice cube. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix
open scoped Matrix

abbrev CubeIndex (d n : ℕ) := Fin d → Fin n

variable {d n : ℕ}

/-- Coordinates of the zero-based side-n cube. -/
def cubeSite (x : CubeIndex d n) : Site d := fun i => (x i).val

theorem cubeSite_injective : Function.Injective (cubeSite : CubeIndex d n → Site d) := by
  intro x y h
  funext i
  have hi : ((x i).val : ℤ) = (y i).val := congrFun h i
  exact Fin.ext (by exact_mod_cast hi)

/-- A translated cube, with the fixed integer lattice coordinates. -/
def cubeEmbedding (base : Site d) : CubeIndex d n ↪ Site d :=
  ⟨fun x => base + cubeSite x, fun _ _ h => cubeSite_injective (add_left_cancel h)⟩

theorem cubeEmbedding_apply (base : Site d) (x : CubeIndex d n) (i : Fin d) :
    cubeEmbedding base x i = base i + (x i : ℕ) := rfl

/-- Every internal nearest-neighbor bond is open. -/
def cubeAdjacencyInt (d n : ℕ) : Matrix (CubeIndex d n) (CubeIndex d n) ℤ :=
  fun x y => ∑ i : Fin d, ((if cubeSite x + unit i = cubeSite y then 1 else 0) +
    (if cubeSite x - unit i = cubeSite y then 1 else 0))

def cubeAdjacency (d n : ℕ) : Matrix (CubeIndex d n) (CubeIndex d n) ℝ :=
  (cubeAdjacencyInt d n).map (Int.castRingHom ℝ)

def cubeHamiltonianInt (d n : ℕ) : Matrix (CubeIndex d n) (CubeIndex d n) ℤ :=
  (2 * (d : ℤ)) • 1 - cubeAdjacencyInt d n

def cubeHamiltonian (d n : ℕ) : Matrix (CubeIndex d n) (CubeIndex d n) ℝ :=
  (2 * (d : ℝ)) • 1 - cubeAdjacency d n

theorem cubeHamiltonian_eq_integer_cast (d n : ℕ) :
    (cubeHamiltonianInt d n).map (Int.castRingHom ℝ) = cubeHamiltonian d n := by
  rw [cubeHamiltonianInt, cubeHamiltonian, cubeAdjacency, Matrix.map_sub] <;>
    try exact map_sub (Int.castRingHom ℝ)
  congr 1
  ext x y
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  by_cases h : x = y <;> simp [Matrix.one_apply, h]

theorem cubeAdjacency_apply (x y : CubeIndex d n) :
    cubeAdjacency d n x y =
      ∑ i : Fin d, ((if cubeSite x + unit i = cubeSite y then 1 else 0) +
        (if cubeSite x - unit i = cubeSite y then 1 else 0)) := by
  simp only [cubeAdjacency, Matrix.map_apply, cubeAdjacencyInt, map_sum, map_add]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num

theorem cubeAdjacency_nonneg (x y : CubeIndex d n) : 0 ≤ cubeAdjacency d n x y := by
  rw [cubeAdjacency_apply]
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

theorem cubeAdjacency_transpose (d n : ℕ) : (cubeAdjacency d n).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, cubeAdjacency_apply, cubeAdjacency_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : cubeSite y + unit i = cubeSite x ↔ cubeSite x - unit i = cubeSite y := by
    rw [sub_eq_iff_eq_add, eq_comm]
  have h₂ : cubeSite y - unit i = cubeSite x ↔ cubeSite x + unit i = cubeSite y := by
    rw [sub_eq_iff_eq_add, eq_comm]
  simp only [h₁, h₂]
  exact add_comm _ _

theorem cubeHamiltonian_isHermitian (d n : ℕ) : (cubeHamiltonian d n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [cubeHamiltonian, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    (cubeAdjacency_transpose d n).eq]

/-- A positive coordinate step stays in the cube precisely below the
last layer of that coordinate. -/
theorem cubeSite_add_unit_mem_range (x : CubeIndex d n) (i : Fin d) :
    cubeSite x + unit i ∈ Set.range (cubeSite : CubeIndex d n → Site d) ↔
      (x i).val + 1 < n := by
  constructor
  · rintro ⟨y, hy⟩
    have hc := congrFun hy i
    simp [cubeSite, Pi.add_apply, unit] at hc
    have hy' := (y i).isLt
    omega
  · intro hx
    let y := Function.update x i ⟨(x i).val + 1, hx⟩
    refine ⟨y, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      simp [cubeSite, y, unit]
    · simp [cubeSite, y, unit, hji]

/-- A negative coordinate step stays in the cube precisely above its
initial layer. -/
theorem cubeSite_sub_unit_mem_range (x : CubeIndex d n) (i : Fin d) :
    cubeSite x - unit i ∈ Set.range (cubeSite : CubeIndex d n → Site d) ↔
      0 < (x i).val := by
  constructor
  · rintro ⟨y, hy⟩
    have hc := congrFun hy i
    simp [cubeSite, Pi.sub_apply, unit] at hc
    omega
  · intro hx
    let y := Function.update x i ⟨(x i).val - 1, by omega⟩
    refine ⟨y, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      have hx' : 1 ≤ (x i).val := by omega
      simp [cubeSite, y, unit, Nat.cast_sub hx']
    · simp [cubeSite, y, unit, hji]

private theorem sum_cubeSite_eq_indicator (y : Site d) :
    ∑ x : CubeIndex d n, (if y = cubeSite x then (1 : ℝ) else 0) =
      if y ∈ Set.range (cubeSite : CubeIndex d n → Site d) then 1 else 0 := by
  classical
  by_cases h : y ∈ Set.range (cubeSite : CubeIndex d n → Site d)
  · obtain ⟨x, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
    · simp
    · intro z _ hz
      exact if_neg fun he => hz (cubeSite_injective he.symm)
  · have hn : ∀ x : CubeIndex d n, y ≠ cubeSite x := fun x hx => h ⟨x, hx.symm⟩
    simp [hn, h]

/-- The row sum is the number of neighbors retained by the cube. -/
theorem cubeAdjacency_row_sum (x : CubeIndex d n) :
    ∑ y, cubeAdjacency d n x y =
      ∑ i : Fin d, ((if (x i).val + 1 < n then (1 : ℝ) else 0) +
        (if 0 < (x i).val then 1 else 0)) := by
  classical
  simp only [cubeAdjacency_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, sum_cubeSite_eq_indicator, cubeSite_add_unit_mem_range,
    cubeSite_sub_unit_mem_range]

theorem cubeAdjacency_row_sum_le (x : CubeIndex d n) :
    ∑ y, cubeAdjacency d n x y ≤ 2 * (d : ℝ) := by
  rw [cubeAdjacency_row_sum]
  calc
    _ ≤ ∑ _i : Fin d, (2 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = _ := by simp [mul_comm]

theorem cubeAdjacency_row_sum_lt_of_initial (x : CubeIndex d n) (i : Fin d)
    (hi : (x i).val = 0) : ∑ y, cubeAdjacency d n x y < 2 * (d : ℝ) := by
  rw [cubeAdjacency_row_sum, show 2 * (d : ℝ) = ∑ _i : Fin d, (2 : ℝ) by simp [mul_comm]]
  apply Finset.sum_lt_sum
  · intro j _
    split_ifs <;> norm_num
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [hi, Nat.lt_irrefl, if_false, add_zero]
    split_ifs <;> norm_num

/-- An actual internal forward or backward bond contributes at least
one to the real adjacency matrix. -/
theorem cubeAdjacency_ge_one_of_step {x y : CubeIndex d n} {i : Fin d}
    (h : cubeSite x + unit i = cubeSite y ∨ cubeSite x - unit i = cubeSite y) :
    1 ≤ cubeAdjacency d n x y := by
  rw [cubeAdjacency_apply]
  apply le_trans _ (Finset.single_le_sum (f := fun k : Fin d =>
    ((if cubeSite x + unit k = cubeSite y then (1 : ℝ) else 0) +
      (if cubeSite x - unit k = cubeSite y then 1 else 0)))
    (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i))
  rcases h with h | h <;> simp [h] <;> split_ifs <;> norm_num

end QuantumPercolation.Finite
