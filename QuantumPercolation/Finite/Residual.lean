import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Spectral residual bounds on the finite-dimensional complementary space
used for the gap estimate and the deterministic comparison in Section 6. -/

namespace QuantumPercolation.Finite

open LinearMap Module.End

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A lower bound for the distance of all eigenvalues to the target gives
the same lower bound for the residual of a unit vector. -/
theorem mul_norm_le_norm_residual {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {z r : ℝ}
    (hr : 0 ≤ r)
    (hgap : ∀ i, r ≤ |hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i - z|) (v : E) :
    r * ‖v‖ ≤ ‖A v - z • v‖ := by
  let b := hA.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      b.repr (A v - z • v) i =
        (hA.eigenvalues rfl i - z) * b.repr v i := by
    rw [map_sub, map_smul]
    change b.repr (A v) i - z * b.repr v i = _
    rw [show b.repr (A v) i = hA.eigenvalues rfl i * b.repr v i from
      hA.eigenvectorBasis_apply_self_apply rfl v i, sub_mul]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [← b.repr.norm_map (A v - z • v), ← b.repr.norm_map v, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hcoord, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs (hA.eigenvalues rfl i - z)]
  exact pow_le_pow_left₀ hr (hgap i) 2

/-- Compare the sample and completion on the same complementary subspace.
Control of the difference on the competing eigenvectors suffices. -/
theorem le_abs_sub_of_eigenvector_residual {A T : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    {z r δ t : ℝ} (hr : 0 ≤ r)
    (hgap : ∀ i, r ≤ |hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i - z|)
    {v : E} (hu : ‖v‖ = 1) (hv : v ∈ eigenspace T t) (hpert : ‖A v - T v‖ ≤ δ) :
    r - δ ≤ |t - z| := by
  have hdecomp : A v - z • v = (A v - T v) + (t - z) • v := by
    rw [mem_eigenspace_iff.mp hv, sub_smul]
    abel
  have hlo := mul_norm_le_norm_residual hA hr hgap v
  rw [hu, mul_one, hdecomp] at hlo
  have hhi := norm_add_le (A v - T v) ((t - z) • v)
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one] at hhi
  linarith

/-- A uniform lower residual bound gives an inverse of controlled norm on
the whole finite-dimensional space, including the zero space. -/
theorem exists_inverse_norm_le_of_residual_bound (T : E →ₗ[ℝ] E) {r : ℝ} (hr : 0 < r)
    (h : ∀ v : E, r * ‖v‖ ≤ ‖T v‖) :
    ∃ e : E ≃ₗ[ℝ] E, e.toLinearMap = T ∧ ‖e.symm.toLinearMap.toContinuousLinearMap‖ ≤ r⁻¹ := by
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hb := h v
    rw [LinearMap.mem_ker.mp hv, norm_zero] at hb
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hb hr) (norm_nonneg _))
  let e := LinearEquiv.ofBijective T ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun y => ?_⟩
  change ‖e.symm y‖ ≤ r⁻¹ * ‖y‖
  have hb := h (e.symm y)
  change r * ‖e.symm y‖ ≤ ‖e (e.symm y)‖ at hb
  rw [e.apply_symm_apply] at hb
  rwa [← div_eq_inv_mul, le_div_iff₀' hr]

/-- A sample gap of radius r and a perturbation residual at most δ on
each competing unit eigenvector within the desired gap give an inverse of norm at most 1/(r-δ).
Here both operators already act on the same complementary space. -/
theorem exists_shift_inverse_norm_le_of_comparison_near {A T : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (hT : T.IsSymmetric) {z r δ : ℝ} (hr : 0 ≤ r) (hδ : δ < r)
    (hgap : ∀ i, r ≤ |hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i - z|)
    (hpert : ∀ t (v : E), |t - z| < r - δ → v ∈ eigenspace T t → ‖v‖ = 1 → ‖A v - T v‖ ≤ δ) :
    ∃ e : E ≃ₗ[ℝ] E, e.toLinearMap = z • LinearMap.id - T ∧
      ‖e.symm.toLinearMap.toContinuousLinearMap‖ ≤ (r - δ)⁻¹ := by
  have hnew (i : Fin (Module.finrank ℝ E)) :
      r - δ ≤ |hT.eigenvalues rfl i - z| := by
    by_contra! hnear
    let v := hT.eigenvectorBasis rfl i
    have hv : v ∈ eigenspace T (hT.eigenvalues rfl i) :=
      mem_eigenspace_iff.mpr (hT.apply_eigenvectorBasis rfl i)
    have hu : ‖v‖ = 1 := (hT.eigenvectorBasis rfl).orthonormal.1 i
    exact (not_le_of_gt hnear) (le_abs_sub_of_eigenvector_residual hA hr hgap hu hv
      (hpert _ _ hnear hv hu))
  refine exists_inverse_norm_le_of_residual_bound _ (sub_pos.mpr hδ) fun v => ?_
  change (r - δ) * ‖v‖ ≤ ‖z • v - T v‖
  rw [norm_sub_rev]
  exact mul_norm_le_norm_residual hT (sub_nonneg.mpr hδ.le) hnew v

/-- A sample gap of radius r and a perturbation residual at most δ on
each competing unit eigenvector give an inverse of norm at most 1/(r-δ).
Here both operators already act on the same complementary space. -/
theorem exists_shift_inverse_norm_le_of_comparison {A T : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (hT : T.IsSymmetric) {z r δ : ℝ} (hr : 0 ≤ r) (hδ : δ < r)
    (hgap : ∀ i, r ≤ |hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i - z|)
    (hpert : ∀ t (v : E), v ∈ eigenspace T t → ‖v‖ = 1 → ‖A v - T v‖ ≤ δ) :
    ∃ e : E ≃ₗ[ℝ] E, e.toLinearMap = z • LinearMap.id - T ∧
      ‖e.symm.toLinearMap.toContinuousLinearMap‖ ≤ (r - δ)⁻¹ := by
  exact exists_shift_inverse_norm_le_of_comparison_near hA hT hr hδ hgap
    (fun t v _ => hpert t v)

end QuantumPercolation.Finite
