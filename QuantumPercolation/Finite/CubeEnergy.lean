import QuantumPercolation.Finite.CubeEnergyForm
import QuantumPercolation.Finite.Background

/-! The algebraic lowest cube energy tending to zero. -/

namespace QuantumPercolation.Finite

open Matrix LinearMap Module.End
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A lower bound for the eigenvalues of a real symmetric matrix
bounds its quadratic form from below. -/
theorem matrix_quadratic_ge_of_eigenvalues (M : Matrix ι ι ℝ)
    (hM : M.toEuclideanLin.IsSymmetric) {energy : ℝ}
    (hmin : ∀ i, energy ≤ hM.eigenvalues (rfl : Module.finrank ℝ (EuclideanSpace ℝ ι) =
      Module.finrank ℝ (EuclideanSpace ℝ ι)) i)
    (v : EuclideanSpace ℝ ι) :
    energy * ‖v‖^2 ≤ M.toQuadraticForm' (⇑v) := by
  let b := hM.eigenvectorBasis (rfl : Module.finrank ℝ (EuclideanSpace ℝ ι) =
    Module.finrank ℝ (EuclideanSpace ℝ ι))
  have hform : M.toQuadraticForm' (⇑v) = inner ℝ v (M.toEuclideanLin v) := by
    rw [matrixQuadratic_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm]
    rfl
  rw [hform, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, ← b.repr.norm_map v, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hcoord := hM.eigenvectorBasis_apply_self_apply rfl v i
  change b.repr (M.toEuclideanLin v) i = hM.eigenvalues rfl i * b.repr v i at hcoord
  rw [hcoord, show hM.eigenvalues rfl i * b.repr v i * b.repr v i =
    hM.eigenvalues rfl i * (b.repr v i)^2 by ring]
  exact mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)

variable {d n : ℕ}

/-- The finite all-open cube has a real normalized ground eigenvector
at an algebraic energy strictly above zero and at most 2d/n. -/
theorem exists_cube_ground_energy (hd : 0 < d) (hn : 0 < n) :
    ∃ energy : ℝ, IsAlgebraic ℚ energy ∧ 0 < energy ∧ energy ≤ 2*(d : ℝ)/n ∧
      (∀ μ : ℝ, HasEigenvalue (cubeHamiltonian d n).toEuclideanLin μ → energy ≤ μ) ∧
      ∃ v : EuclideanSpace ℝ (CubeIndex d n), ‖v‖ = 1 ∧
        (cubeHamiltonian d n).toEuclideanLin v = energy • v := by
  let M := cubeHamiltonian d n
  let hM : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (cubeHamiltonian_isHermitian d n)
  let E := EuclideanSpace ℝ (CubeIndex d n)
  let N := Module.finrank ℝ E
  have hN : 0 < N := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (CubeIndex d n))
    rw [finrank_euclideanSpace]
    exact Fintype.card_pos
  let j : Fin N := ⟨N-1, by omega⟩
  let energy := hM.eigenvalues (rfl : Module.finrank ℝ E = N) j
  let v := hM.eigenvectorBasis (rfl : Module.finrank ℝ E = N) j
  have hmin (i : Fin N) : energy ≤ hM.eigenvalues (rfl : Module.finrank ℝ E = N) i :=
    hM.eigenvalues_antitone rfl (by change i.val ≤ j.val; dsimp [j]; omega)
  have hv : M.toEuclideanLin v = energy • v := hM.apply_eigenvectorBasis rfl j
  have hnorm : ‖v‖ = 1 := (hM.eigenvectorBasis (rfl : Module.finrank ℝ E = N)).orthonormal.1 j
  have hvne : (⇑v : CubeIndex d n → ℝ) ≠ 0 := by
    intro h
    have hz : v = 0 := PiLp.ext fun i => by simpa using congrFun h i
    simp [hz] at hnorm
  have henergypos : 0 < energy := by
    have hp := cubeHamiltonian_quadratic_pos hd (⇑v) hvne
    change 0 < M.toQuadraticForm' (⇑v) at hp
    have he : M *ᵥ ⇑v = energy • ⇑v := congrArg WithLp.ofLp hv
    rw [matrixQuadratic_apply, he, dotProduct_smul, smul_eq_mul, dotProduct] at hp
    have hnq : ∑ i, v i * v i = 1 := by
      have heq := EuclideanSpace.real_norm_sq_eq v
      rw [hnorm, one_pow] at heq
      simpa only [pow_two] using heq.symm
    change 0 < energy * (∑ i, v i * v i) at hp
    simpa [hnq] using hp
  let ones : E := WithLp.toLp 2 (fun _ : CubeIndex d n => (1 : ℝ))
  have hones : ‖ones‖^2 = (n : ℝ)^d := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [ones, CubeIndex]
  have hupper := matrix_quadratic_ge_of_eigenvalues M hM hmin ones
  rw [hones] at hupper
  change energy * (n : ℝ)^d ≤ (cubeHamiltonian d n).toQuadraticForm' (fun _ => 1) at hupper
  rw [cubeHamiltonian_constant_quadratic hn] at hupper
  have hpow : (n : ℝ)^d = (n : ℝ)^(d-1) * n := by
    calc
      _ = (n : ℝ)^((d-1)+1) := by congr 1; omega
      _ = _ := pow_succ _ _
  rw [hpow] at hupper
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbound : energy ≤ 2*(d : ℝ)/n := by
    apply (le_div_iff₀ hn').mpr
    apply (mul_le_mul_iff_of_pos_left (pow_pos hn' (d-1))).mp
    calc
      _ = energy * ((n : ℝ)^(d-1)*n) := by ring
      _ ≤ _ := hupper.trans_eq (by ring)
  have hAlgebraic : IsAlgebraic ℚ energy := by
    by_contra htr
    have hZ : Transcendental ℤ energy :=
      (show Transcendental ℚ energy from htr).restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
    have hu := isUnit_shift_of_transcendental (cubeHamiltonianInt d n) hZ
    rw [cubeHamiltonian_eq_integer_cast] at hu
    have hs := (hM.hasEigenvalue_eigenvalues (rfl : Module.finrank ℝ E = N) j).mem_spectrum
    change energy ∈ spectrum ℝ (cubeHamiltonian d n).toEuclideanLin at hs
    rw [Matrix.spectrum_toLpLin 2] at hs
    have hnunit := spectrum.mem_iff.mp hs
    rw [Algebra.algebraMap_eq_smul_one] at hnunit
    exact hnunit hu
  refine ⟨energy, hAlgebraic, henergypos, hbound, ?_, v, hnorm, hv⟩
  intro μ hμ
  obtain ⟨i, he⟩ := hM.exists_eigenvalues_eq (rfl : Module.finrank ℝ E = N) hμ
  exact (hmin i).trans_eq he

end QuantumPercolation.Finite
