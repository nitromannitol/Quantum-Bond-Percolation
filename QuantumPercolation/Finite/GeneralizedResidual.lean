import QuantumPercolation.Finite.GeneralizedTruncate

/-! Test the finite-box boundary residual against a truncated pointwise solution. -/
namespace QuantumPercolation.Finite
open ContinuousLinearMap Set
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d)) (x : Q)

/-- The residual of each finite spectral level, tested against a wave that
solves the equation throughout the box. -/
theorem level_tested_residual {w : Waves (CellIndex d)} {z : ℝ}
    (hw : ∀ j : Q, cellOperator ω w j.val = (z : ℂ) * w j.val) (t : ℝ) :
    ((z : ℂ) - t) * ⟪extendedLevel ω Q x t, w⟫_ℂ =
      ∑ j : innerBoundary Q, (boxTrace ω Q x t j : ℂ) *
        ⟪exteriorColumn ω Q j.val, w⟫_ℂ := by
  have hcollect : collectSites (boxInclusion Q) (cellOperator ω w) =
      (z : ℂ) • collectSites (boxInclusion Q) w := by
    apply lp.ext
    funext j
    exact hw j
  have hleft : ⟪cellOperator ω (extendedLevel ω Q x t), w⟫_ℂ =
      (z : ℂ) * ⟪extendedLevel ω Q x t, w⟫_ℂ := by
    calc
      _ = ⟪extendedLevel ω Q x t, cellOperator ω w⟫_ℂ :=
        (cellOperator_selfAdjoint ω).isSymmetric _ _
      _ = (z : ℂ) * ⟪extendedLevel ω Q x t, w⟫_ℂ := by
        simp only [extendedLevel, extendSites, adjoint_inner_left, hcollect, inner_smul_right]
  have h := congrArg (fun v : Waves (CellIndex d) => ⟪v,w⟫_ℂ)
    (extendedLevel_residual ω Q x t)
  simp only [inner_sub_left, hleft, inner_smul_left, Complex.conj_ofReal, sum_inner] at h
  rwa [← sub_mul] at h

/-- At a transcendental energy, only visible levels contribute to the tested
column, which is grouped by boundary coordinate before any estimate. -/
theorem generalized_boundary_identity {w : Waves (CellIndex d)} {z : ℝ}
    (hz : Transcendental ℚ z)
    (hw : ∀ j : Q, cellOperator ω w j.val = (z : ℂ) * w j.val) :
    w x.val = ∑ j : innerBoundary Q,
      (boundaryColumn (boxPoles ω Q x) (boxTrace ω Q x) z j : ℂ) *
        ⟪exteriorColumn ω Q j.val, w⟫_ℂ := by
  classical
  have hne (t : ℝ) (ht : t ∈ levels (boxMatrix_symmetric ω Q)) :
      (z : ℂ) - t ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne
        (fun e => transcendental_not_level ω Q hz (e.symm ▸ ht)))
  have hvisible (t : boxPoles ω Q x) :
      ⟪extendedLevel ω Q x t.val, w⟫_ℂ =
        ∑ j : innerBoundary Q, ((boxTrace ω Q x t.val j / (z-t.val) : ℝ) : ℂ) *
          ⟪exteriorColumn ω Q j.val, w⟫_ℂ := by
    have ht := hne t.val (Finset.mem_filter.mp t.property).1
    have h := level_tested_residual ω Q x hw t.val
    apply (mul_left_cancel₀ ht)
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_div, Complex.ofReal_sub, ← mul_assoc,
      mul_comm ((z : ℂ) - t.val), div_mul_cancel₀ _ ht]
  have hremovable (t : removable ω Q x) : ⟪extendedLevel ω Q x t.val, w⟫_ℂ = 0 := by
    have ht := hne t.val (Finset.mem_filter.mp t.property).1
    have h := level_tested_residual ω Q x hw t.val
    have hzj (j : innerBoundary Q) : boxTrace ω Q x t.val j = 0 :=
      by_contra fun hn => (Finset.mem_filter.mp t.property).2 ⟨j,hn⟩
    simp only [hzj, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ht
  rw [← inner_delta, ← sum_extendedLevel ω Q x, inner_add_left, sum_inner, sum_inner]
  simp only [hvisible, hremovable, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [boundaryColumn, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_attach (boxPoles ω Q x) (fun t =>
    ((boxTrace ω Q x t j / (z-t) : ℝ) : ℂ) * ⟪exteriorColumn ω Q j.val, w⟫_ℂ)

theorem generalized_good_box_le {w : Waves (CellIndex d)} {z a b τ : ℝ}
    (hz : Transcendental ℚ z) (hτ : 0 ≤ τ)
    (hgood : z ∈ Icc a b \ polynomialBad a b (boxPolynomial ω Q x τ))
    (hw : ∀ j : Q, cellOperator ω w j.val = (z : ℂ) * w j.val) :
    ‖w x.val‖ ≤ (innerBoundary Q).card * (τ * gammaTop d) * ‖w‖ := by
  classical
  have hn : z ∉ boxPoles ω Q x := fun h => transcendental_not_level ω Q hz
    (Finset.mem_filter.mp h).1
  have hlt : (boxPolynomial ω Q x τ).eval z < 0 :=
    lt_of_not_ge fun h => hgood.2 ⟨hgood.1,h⟩
  have hs : ∑ j, (boundaryColumn (boxPoles ω Q x) (boxTrace ω Q x) z j)^2 < τ^2 :=
    lt_of_not_ge (fun h => hlt.not_ge ((boundaryPolynomial_regular _ _ hn τ).mpr h))
  have hcoord (j : innerBoundary Q) :
      ‖(boundaryColumn (boxPoles ω Q x) (boxTrace ω Q x) z j : ℂ)‖ ≤ τ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq ((Finset.single_le_sum (fun i _ => sq_nonneg
      (boundaryColumn (boxPoles ω Q x) (boxTrace ω Q x) z i)) (Finset.mem_univ j)).trans hs.le) hτ
  rw [generalized_boundary_identity ω Q x hz hw]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : innerBoundary Q, τ * gammaTop d * ‖w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hcoord j) ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_exteriorColumn_le ω Q j.val) (norm_nonneg _)))
        (norm_nonneg _) hτ
    _ = _ := by simp [mul_assoc]

end
end QuantumPercolation.Finite
