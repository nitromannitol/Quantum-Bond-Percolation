import QuantumPercolation.SpectralResolution
import QuantumPercolation.SpectralPoles

/-! Bounded multipliers on the good set and the grouped boundary terms of §3.2. -/

namespace QuantumPercolation
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

theorem BorelBounded.integrable {f : ℝ → ℂ} (hf : BorelBounded f)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable hf.2.choose (ae_of_all _ hf.2.choose_spec)

theorem BorelBounded.weightedSum {α : Type} (s : Finset α) (c : α → ℂ) (g : α → ℝ → ℂ)
    (hg : ∀ i ∈ s, BorelBounded (g i)) :
    BorelBounded (fun t => ∑ i ∈ s, c i * g i t) := by
  choose! C hC using fun i hi => (hg i hi).2
  refine ⟨Finset.measurable_fun_sum s fun i hi => measurable_const.mul (hg i hi).1,
    ∑ i ∈ s, ‖c i‖ * C i, fun t => (norm_sum_le _ _).trans ?_⟩
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC i hi t) (norm_nonneg _)

theorem Resolution.weightedSum {ι α : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)
    (s : Finset α) (c : α → ℂ) (g : α → ℝ → ℂ) (hg : ∀ i, BorelBounded (g i)) :
    S.apply _ (BorelBounded.weightedSum s c g (fun i _ => hg i)) =
      ∑ i ∈ s, c i • S.apply (g i) (hg i) := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro u
  letI := S.finite u
  apply (starRingEnd ℂ).injective
  simp only [ContinuousLinearMap.coe_coe, inner_conj_symm,
    _root_.sum_apply, inner_sum, _root_.smul_apply, inner_smul_right, S.integral]
  rw [integral_finsetSum s (fun i _ => ((hg i).integrable _).const_mul (c i))]
  simp only [integral_const_mul]

noncomputable def poleQuotient (f : ℝ → ℂ) (t z : ℝ) := f z / ((z : ℂ) - t)

theorem quotient_bounded {f : ℝ → ℂ} {t : ℝ} (hf : BorelBounded f)
    (ht : ∀ᶠ z in 𝓝 t, f z = 0) : BorelBounded (poleQuotient f t) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨hf.1.div (Complex.measurable_ofReal.sub measurable_const), C / r, ?_⟩
  intro z
  by_cases h : dist z t < r
  · have he : f z = 0 := hball h
    simpa [poleQuotient,he] using div_nonneg ((norm_nonneg _).trans (hC z)) hr.le
  · rw [poleQuotient, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← Real.dist_eq]
    exact div_le_div₀ ((norm_nonneg _).trans (hC z)) (hC z) hr (le_of_not_gt h)

theorem vanishes_near_visible {β : Type} [Fintype β] {s : Finset ℝ} {v : ℝ → β → ℝ}
    {t a b τ : ℝ} (ht : t ∈ s) (hv : ∃ i, v t i ≠ 0)
    {f : ℝ → ℂ} (hf : Admissible (Icc a b \ polynomialBad a b (boundaryPolynomial s v τ)) f) :
    ∀ᶠ z in 𝓝 t, f z = 0 := by
  have hp := strict_at_visible_pole s v ht hv τ
  filter_upwards [(boundaryPolynomial s v τ).continuous.continuousAt.eventually
    (lt_mem_nhds hp)] with z hz
  exact hf.2.2 z (fun h => h.2 ⟨h.1, le_of_lt hz⟩)

/-- Visible spectral residues contribute only the exterior terms. We collect
by boundary coordinate before any norm estimate. -/
theorem Resolution.visible_column {ι α β : Type} [Fintype α] [Fintype β]
    {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)
    (e : α → ℝ) (p : α → Waves ι) (v : α → β → ℂ) (b : β → Waves ι)
    (hp : ∀ i, T (p i) - (e i : ℂ) • p i = ∑ j, v i j • b j)
    {f : ℝ → ℂ} (hf : BorelBounded f) (hz : ∀ i, ∀ᶠ z in 𝓝 (e i), f z = 0) :
    S.apply f hf (∑ i, p i) - ∑ i, f (e i) • p i =
      ∑ j, S.apply _ (BorelBounded.weightedSum Finset.univ (fun i => v i j)
        (fun i => poleQuotient f (e i)) (fun i _ => quotient_bounded hf (hz i))) (b j) := by
  have hg (i : α) := quotient_bounded hf (hz i)
  have he (i : α) : f (e i) = 0 := (hz i).self_of_nhds
  have h (i : α) : S.apply f hf (p i) =
      ∑ j, v i j • S.apply _ (hg i) (b j) := by
    have hmul (z : ℝ) : f z = poleQuotient f (e i) z * ((z : ℂ) - e i) := by
      by_cases hzi : z = e i
      · simp [hzi, he]
      · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (Complex.ofReal_injective.ne hzi))).symm
    rw [S.shift f _ hf (hg i) (e i) hmul, hp, map_sum]
    simp only [map_smul]
  simp only [map_sum, h, he, zero_smul, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [S.weightedSum Finset.univ (fun i => v i j) _ hg, _root_.sum_apply]
  simp only [_root_.smul_apply]

end QuantumPercolation
