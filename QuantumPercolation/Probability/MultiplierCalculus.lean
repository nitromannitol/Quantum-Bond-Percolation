import QuantumPercolation.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scalar spectral norm and strong-convergence consequences of X3.
The normalization and compact support laws of a spectral resolution
are stated separately where needed. -/

namespace QuantumPercolation

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace Resolution

variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)

theorem bounded_sub {f g : ℝ → ℂ} (hf : BorelBounded f) (hg : BorelBounded g) :
    BorelBounded (fun t => f t - g t) := by
  obtain ⟨hf, Cf, hCf⟩ := hf
  obtain ⟨hg, Cg, hCg⟩ := hg
  exact ⟨hf.sub hg, Cf+Cg, fun t => (norm_sub_le _ _).trans (add_le_add (hCf _) (hCg _))⟩

theorem apply_congr {f g : ℝ → ℂ} (hf : BorelBounded f) (hg : BorelBounded g)
    (he : f = g) : S.apply f hf = S.apply g hg := by
  subst g
  rfl

theorem apply_sub (f g : ℝ → ℂ) (hf : BorelBounded f) (hg : BorelBounded g) :
    S.apply (fun t => f t - g t) (bounded_sub hf hg) = S.apply f hf - S.apply g hg := by
  have he : (fun t => f t - g t + g t) = f := funext fun t => sub_add_cancel _ _
  have h := S.add (fun t => f t - g t) g (bounded_sub hf hg) hg (he.symm ▸ hf)
  have h' : S.apply f hf = S.apply (fun t => f t - g t) (bounded_sub hf hg) + S.apply g hg := by
    exact (S.apply_congr _ hf he).symm.trans h
  exact eq_sub_of_add_eq h'.symm

theorem apply_norm_sq (f : ℝ → ℂ) (hf : BorelBounded f) (u : Waves ι) :
    ‖S.apply f hf u‖^2 = ∫ t, ‖f t‖^2 ∂S.mass u := by
  obtain ⟨C, hC⟩ := hf.2
  have hstar : BorelBounded (fun t => star (f t)) :=
    ⟨Complex.continuous_conj.measurable.comp hf.1, C, by simpa using hC⟩
  have hmul : BorelBounded (fun t => star (f t) * f t) :=
    ⟨hstar.1.mul hf.1, C*C, fun t => by
      rw [norm_mul, norm_star]
      have hC0 := (norm_nonneg _).trans (hC t)
      gcongr
      all_goals exact hC t⟩
  have hs : (fun t => star (f t) * f t) = fun t => ((‖f t‖^2 : ℝ) : ℂ) := by
    funext t
    simp only [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have he : ⟪S.apply f hf u, S.apply f hf u⟫_ℂ = ∫ t, star (f t) * f t ∂S.mass u := by
    rw [← ContinuousLinearMap.adjoint_inner_right, S.adjoint f hf hstar, ← ContinuousLinearMap.comp_apply,
      ← S.mul _ _ hstar hf hmul, S.integral]
  rw [inner_self_eq_norm_sq_to_K, hs, integral_complex_ofReal] at he
  have he' := congrArg Complex.re he
  simpa [pow_two, Complex.mul_re] using he'

/-- Equality almost everywhere for a scalar spectral measure implies
equality of the two bounded calculus vectors. -/
theorem apply_eq_of_mass_ae (f g : ℝ → ℂ) (hf : BorelBounded f) (hg : BorelBounded g)
    (u : Waves ι) (he : f =ᵐ[S.mass u] g) : S.apply f hf u = S.apply g hg u := by
  have h := S.apply_norm_sq (fun t => f t - g t) (bounded_sub hf hg) u
  rw [S.apply_sub, sub_apply] at h
  have hi : (∫ t, ‖f t - g t‖^2 ∂S.mass u) = 0 := by
    calc
      _ = ∫ _t, (0 : ℝ) ∂S.mass u := by
        apply integral_congr_ae
        filter_upwards [he] with t ht
        simp [ht]
      _ = 0 := integral_zero _ _
  rw [hi, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
  exact h

/-- Bounded pointwise convergence of the multiplier entries. The
bound is needed only on the scalar measure's almost-everywhere support. -/
theorem tendsto_apply_entry {f : ℝ → ℂ} {F : ℕ → ℝ → ℂ}
    (hf : BorelBounded f) (hF : ∀ n, BorelBounded (F n)) (u : Waves ι) (x : ι)
    {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂S.mass u, ∀ n, ‖F n t - f t‖ ≤ C)
    (hlim : ∀ᵐ t ∂S.mass u, Tendsto (fun n => F n t) atTop (nhds (f t))) :
    Tendsto (fun n => S.apply (F n) (hF n) u x) atTop (nhds (S.apply f hf u x)) := by
  letI := S.finite u
  have hsq : Tendsto (fun n => ∫ t, ‖F n t - f t‖^2 ∂S.mass u) atTop (nhds 0) := by
    simpa using (tendsto_integral_of_dominated_convergence (fun _ => C^2)
      (F := fun n t => ‖F n t - f t‖^2) (f := fun _ => (0:ℝ))
      (fun n => (((hF n).1.sub hf.1).norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n => hbound.mono fun t ht => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (ht n) _)
      (hlim.mono fun t ht => by
        have h := (ht.sub (tendsto_const_nhds (x := f t))).norm.pow 2
        simpa using h))
  have hnorm : Tendsto (fun n => ‖S.apply (F n) (hF n) u - S.apply f hf u‖^2)
      atTop (nhds 0) := by
    convert hsq using 1
    funext n
    rw [← sub_apply, ← S.apply_sub (F n) f (hF n) hf, S.apply_norm_sq]
  have hroot : Tendsto (fun n => ‖S.apply (F n) (hF n) u - S.apply f hf u‖) atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hnorm
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    lp.norm_apply_le_norm (by norm_num) (S.apply (F n) (hF n) u - S.apply f hf u) x) hroot

end Resolution
end QuantumPercolation
