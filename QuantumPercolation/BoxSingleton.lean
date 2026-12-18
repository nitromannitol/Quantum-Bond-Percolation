import QuantumPercolation.BoxEstimate
import QuantumPercolation.SpectralComplete

/-! Compact approximation of the singleton projection for each good box. -/

namespace QuantumPercolation
open Set Function
noncomputable section
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι}

theorem Resolution.indicator (S : Resolution T) (s : Set ℝ) (hs : MeasurableSet s)
    (h : BorelBounded (s.indicator (fun _ => (1 : ℂ)))) :
    S.apply _ h = S.proj s hs := by
  have h' : BorelBounded (fun t => ∑ _ : Unit, s.indicator (fun _ => (1 : ℂ)) t) := by
    simpa using h
  simpa using S.simple Unit (fun _ => s) (fun _ => hs) (fun _ => 1) h'

variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d)) (x : Q)
  {a b τ z : ℝ}

theorem extendedLevel_eq_zero {z : ℝ} (hz : z ∉ levels (boxMatrix_symmetric ω Q)) :
    extendedLevel ω Q x z = 0 := by
  have he : ∀ i, (boxMatrix_symmetric ω Q).eigenvalues i ≠ z :=
    fun i h => hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  simp [extendedLevel, boxLevel, levelVector, he]

theorem finiteColumn_singleton (z : ℝ) :
    finiteColumn ω Q x (({z} : Set ℝ).indicator (fun _ => (1 : ℂ))) = extendedLevel ω Q x z := by
  unfold finiteColumn
  rw [Finset.sum_eq_single z]
  · simp
  · intro t _ h
    simp [h]
  · intro hz
    simp [extendedLevel_eq_zero ω Q x hz]

theorem singleton_approximation (S : Resolution (cellOperator ω)) (hτ : 0 ≤ τ)
    (hz : z ∈ Icc a b \ polynomialBad a b (boxPolynomial ω Q x τ)) :
    (support ⇑(extendedLevel ω Q x z)).Finite ∧
    cellOperator ω (extendedLevel ω Q x z) = (z : ℂ) • extendedLevel ω Q x z ∧
    ‖S.proj {z} (measurableSet_singleton z) (delta x.val) - extendedLevel ω Q x z‖ ≤
      (innerBoundary Q).card * (τ * gammaTop d) := by
  refine ⟨Q.finite_toSet.subset ?_, ?_, ?_⟩
  · intro y hy
    exact by_contra fun h => hy (boxExtension_zero Q _ h)
  · by_cases ht : z ∈ levels (boxMatrix_symmetric ω Q)
    · classical
      apply removable_eigen
      apply Finset.mem_filter.mpr
      refine ⟨ht, fun h => hz.2 ⟨hz.1, ?_⟩⟩
      exact (strict_at_visible_pole _ _ (Finset.mem_filter.mpr ⟨ht,h⟩) h τ).le
    · rw [extendedLevel_eq_zero ω Q x ht, map_zero, smul_zero]
  · have hf : Admissible (Icc a b \ polynomialBad a b (boxPolynomial ω Q x τ))
        (({z} : Set ℝ).indicator (fun _ => (1 : ℂ))) := by
      refine ⟨measurable_const.indicator (measurableSet_singleton _), ?_, ?_⟩
      · intro t
        by_cases h : t = z <;> simp [h]
      · intro t ht
        have hne : t ≠ z := by rintro rfl; exact ht hz
        simp [hne]
    have he := box_error ω Q x S hτ hf
    rwa [S.indicator _ (measurableSet_singleton z), finiteColumn_singleton] at he

end
end QuantumPercolation
