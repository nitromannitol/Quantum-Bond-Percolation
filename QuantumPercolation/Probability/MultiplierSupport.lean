import QuantumPercolation.Probability.MultiplierCalculus
import QuantumPercolation.SpectralParity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The normalization and norm-interval support laws of X3, and their
consequences for polynomial multipliers clipped to a compact interval. -/

namespace QuantumPercolation

open MeasureTheory Set LatticeProb
open scoped ENNReal InnerProductSpace

/-- Supplementary standard X3 laws for the original spectral resolution.
The interface is independent of percolation, probability, and measurability
in the operator parameter. -/
structure SpectralSupport (X : Calculus) : Prop where
  mass_univ : ∀ {ι : Type} [Countable ι] (T : Waves ι →L[ℂ] Waves ι)
    (hT : IsSelfAdjoint T) (u : Waves ι),
    (X.resolve T hT).mass u Set.univ = ENNReal.ofReal (‖u‖^2)
  mass_compl : ∀ {ι : Type} [Countable ι] (T : Waves ι →L[ℂ] Waves ι)
    (hT : IsSelfAdjoint T) (u : Waves ι),
    (X.resolve T hT).mass u (Set.Icc (-‖T‖) ‖T‖)ᶜ = 0

namespace Resolution
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)

/-- The projection onto an interval containing the scalar spectrum
is the identity. -/
theorem proj_eq_id_of_support (K : Set ℝ) (hK : MeasurableSet K)
    (hnorm : ∀ u, S.mass u univ = ENNReal.ofReal (‖u‖^2))
    (hsupp : ∀ u, S.mass u Kᶜ = 0) :
    S.proj K hK = 1 := by
  have hn (u : Waves ι) : ‖S.proj K hK u‖ ^ 2 = ‖u‖^2 := by
    have hm := measure_add_measure_compl (μ := S.mass u) hK
    rw [hsupp u, add_zero, hnorm u] at hm
    rw [← S.mass_proj u K hK, measureReal_def, hm, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hproj (u : Waves ι) : S.proj K hK (S.proj K hK u) = S.proj K hK u := by
    have h := congrArg (fun A : Waves ι →L[ℂ] Waves ι => A u) (S.proj_mul K K hK hK)
    simpa only [ContinuousLinearMap.comp_apply, inter_self] using h
  apply ContinuousLinearMap.ext
  intro u
  have hzero : S.proj K hK (u - S.proj K hK u) = 0 := by rw [map_sub, hproj, sub_self]
  have h := hn (u - S.proj K hK u)
  rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), eq_comm, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero] at h
  simpa using h.symm

end Resolution

/-- Monomials clipped to a compact spectral norm interval. -/
noncomputable def clippedMonomial (B : ℝ) (c : ℂ) (n : ℕ) : ℝ → ℂ :=
  (Icc (-B) B).indicator (fun t => c * (t : ℂ)^n)

theorem bounded_clippedMonomial {B : ℝ} (hB : 0 ≤ B) (c : ℂ) (n : ℕ) :
    BorelBounded (clippedMonomial B c n) := by
  refine ⟨(measurable_const.mul ((Complex.continuous_ofReal.measurable).pow_const n)).indicator
    measurableSet_Icc, ‖c‖*B^n, ?_⟩
  intro t
  by_cases ht : t ∈ Icc (-B) B
  · rw [clippedMonomial, indicator_of_mem ht, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) _) (norm_nonneg _)
  · simp [clippedMonomial, ht, mul_nonneg (norm_nonneg c) (pow_nonneg hB n)]

namespace Resolution
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)

theorem clippedMonomial_apply {B : ℝ} (hB : 0 ≤ B)
    (hnorm : ∀ u, S.mass u univ = ENNReal.ofReal (‖u‖^2))
    (hsupp : ∀ u, S.mass u (Icc (-B) B)ᶜ = 0)
    (c : ℂ) (n : ℕ) (u : Waves ι) :
    S.apply (clippedMonomial B c n) (bounded_clippedMonomial hB c n) u =
      c • (T^[n] u) := by
  induction n generalizing u with
  | zero =>
    have he : clippedMonomial B c 0 =
        fun t => ∑ _ : Unit, (Icc (-B) B).indicator (fun _ => c) t := by
      funext t; simp [clippedMonomial]
    have hh := S.simple Unit (fun _ => Icc (-B) B)
      (fun _ => measurableSet_Icc) (fun _ => c) (he ▸ bounded_clippedMonomial hB c 0)
    have hu : S.proj (Icc (-B) B) measurableSet_Icc = 1 :=
      S.proj_eq_id_of_support _ measurableSet_Icc hnorm hsupp
    rw [S.apply_congr (bounded_clippedMonomial hB c 0)
      (he ▸ bounded_clippedMonomial hB c 0) he, hh]
    simp [hu]
  | succ n ih =>
    have he (z : ℝ) : clippedMonomial B c (n+1) z =
        clippedMonomial B c n z * ((z:ℂ) - (0:ℝ)) := by
      by_cases hz : z ∈ Icc (-B) B <;> simp [clippedMonomial, hz, pow_succ, mul_assoc]
    rw [S.shift _ _ (bounded_clippedMonomial hB c (n+1)) (bounded_clippedMonomial hB c n) 0 he]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero]
    rw [ih, Function.iterate_succ_apply]

end Resolution

/-- Powers of the actual lattice operator, applied to a coordinate,
have measurable entries by the finite adjacency sum. -/
theorem measurable_H_power_entry {d : ℕ} (n : ℕ) (x y : Site d) :
    Measurable fun ω : Config d => ((H ω)^[n] (delta y)) x := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply', H_apply, hamiltonian, adjacency]
    apply (measurable_const.mul (ih x)).sub
    apply Finset.measurable_fun_sum
    intro i _
    apply Measurable.add
    · exact Measurable.ite ((measurable_pi_apply (x,i) :
          Measurable fun ω : Config d => ω (x,i)) (measurableSet_singleton true))
        (ih (x + LatticeProb.unit i)) measurable_const
    · exact Measurable.ite ((measurable_pi_apply (x-LatticeProb.unit i,i) :
          Measurable fun ω : Config d => ω (x-LatticeProb.unit i,i)) (measurableSet_singleton true))
        (ih (x - LatticeProb.unit i)) measurable_const

theorem lattice_mass_support {d : ℕ} (X : Calculus) (hX : SpectralSupport X)
    (ω : Config d) (u : Waves (Site d)) :
    (latticeResolution X ω).mass u (Icc (-(4*(d:ℝ))) (4*d))ᶜ = 0 := by
  have he := hX.mass_compl (H ω) (H_selfAdjoint ω) u
  apply measure_mono_null _ he
  apply compl_subset_compl.mpr
  exact Icc_subset_Icc (by linarith [norm_H_le ω]) (norm_H_le ω)

end QuantumPercolation
