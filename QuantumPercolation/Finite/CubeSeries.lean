import QuantumPercolation.Finite.CubeClusterModes
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! A square-summable harmonic superposition of disjoint normalized modes. -/
namespace QuantumPercolation.Finite
open LatticeProb ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ}

/-- The paper's coefficients 1/j, indexed from zero. -/
def harmonicCoeff (j : ℕ) : ℂ := ((1 / ((j:ℝ)+1) : ℝ) : ℂ)

@[simp] theorem norm_harmonicCoeff (j : ℕ) : ‖harmonicCoeff j‖ = 1 / ((j:ℝ)+1) := by
  rw [harmonicCoeff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem summable_harmonic_modes (u : ℕ → Waves (Site d)) (hu : Orthonormal ℂ u) :
    Summable (fun j => harmonicCoeff j • u j) := by
  have hs : Summable (fun j : ℕ => 1 / (j:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hs' := (summable_nat_add_iff (f := fun j : ℕ => 1 / (j:ℝ)^2) 1).mpr hs
  have hcoeff : Summable (fun j : ℕ => ‖harmonicCoeff j‖^2) := by
    simpa only [Nat.cast_add, Nat.cast_one, norm_harmonicCoeff, div_pow, one_pow] using hs'
  exact (hu.orthogonalFamily.summable_iff_norm_sq_summable harmonicCoeff).mpr hcoeff

/-- The harmonic superposition stays in the eigenspace of the common energy. -/
theorem harmonic_modes_eigen (ω : Config d) {energy : ℝ} (u : ℕ → Waves (Site d))
    (hu : Orthonormal ℂ u) (he : ∀ j, H ω (u j) = (energy:ℂ) • u j) :
    H ω (∑' j, harmonicCoeff j • u j) = (energy:ℂ) • (∑' j, harmonicCoeff j • u j) := by
  have hs := summable_harmonic_modes u hu
  rw [(H ω).map_tsum hs]
  have hsmul := ((energy:ℂ) • (ContinuousLinearMap.id ℂ (Waves (Site d)))).map_tsum hs
  change (energy:ℂ) • (∑' j, harmonicCoeff j • u j) =
    ∑' j, (energy:ℂ) • (harmonicCoeff j • u j) at hsmul
  rw [hsmul]
  apply tsum_congr
  intro j
  rw [map_smul, he, smul_comm]

/-- Evaluating a superposition is legitimate by continuity of each ℓ² coordinate. -/
theorem harmonic_modes_apply (u : ℕ → Waves (Site d)) (hu : Orthonormal ℂ u)
    (x : Site d) : (∑' j, harmonicCoeff j • u j) x =
      ∑' j, harmonicCoeff j * u j x := by
  let E := lp.evalCLM ℂ (fun _ : Site d => ℂ) 2 x
  exact E.map_tsum (summable_harmonic_modes u hu)

/-- On a specific disjoint support only its own summand survives. -/
theorem harmonic_modes_apply_of_mem (u : ℕ → Waves (Site d)) (hu : Orthonormal ℂ u)
    (S : ℕ → Finset (Site d)) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hsupp : ∀ j x, x ∉ S j → u j x = 0) (j : ℕ) {x : Site d} (hx : x ∈ S j) :
    (∑' j, harmonicCoeff j • u j) x = harmonicCoeff j * u j x := by
  rw [harmonic_modes_apply u hu, tsum_eq_single j]
  intro i hi
  rw [hsupp i x (fun hm => Finset.disjoint_left.mp (hdis hi) hm hx), mul_zero]

/-- The superposition's support is in any shared supporting set. -/
theorem harmonic_modes_zero_off (u : ℕ → Waves (Site d)) (hu : Orthonormal ℂ u)
    {S : Set (Site d)} (hsupp : ∀ j x, x ∉ S → u j x = 0) {x : Site d} (hx : x ∉ S) :
    (∑' j, harmonicCoeff j • u j) x = 0 := by
  rw [harmonic_modes_apply u hu]
  have he (j : ℕ) : harmonicCoeff j * u j x = 0 := by rw [hsupp j x hx, mul_zero]
  exact (tsum_congr he).trans tsum_zero

end
end QuantumPercolation.Finite
