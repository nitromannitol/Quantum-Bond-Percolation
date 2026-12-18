import QuantumPercolation.LastEvent

/-! A summable weighted failure bound gives a uniform moment for the last event. -/

namespace QuantumPercolation
open MeasureTheory Set
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lastEvent_moment (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (L : ℕ)
    (w g : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hg : Summable g)
    (h : ∀ n, w n * P.real (A n) ≤ g n) :
    Integrable (fun ω => w (lastEvent A L ω)) P ∧
      (∫ ω, w (lastEvent A L ω) ∂P) ≤ w L + ∑' n, g n := by
  let f (n : ℕ) := (A n).indicator (fun _ => ENNReal.ofReal (w n))
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hA n)
  have hn (n) : 0 ≤ g n := le_trans (mul_nonneg (hw n) measureReal_nonneg) (h n)
  have hs : 0 ≤ ∑' n, g n := tsum_nonneg hn
  have hb : (∫⁻ ω, ENNReal.ofReal (w (lastEvent A L ω)) ∂P) ≤
      ENNReal.ofReal (w L + ∑' n, g n) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (w L) + ∑' n, f n ω ∂P := by
        apply lintegral_mono
        intro ω
        dsimp only
        rcases lastEvent_cases A L ω with he|he
        · rw [he]
          exact le_add_of_nonneg_right zero_le
        · refine le_trans ?_ (le_add_of_nonneg_left zero_le)
          refine le_trans ?_ (ENNReal.le_tsum (f := fun n => f n ω) (lastEvent A L ω))
          unfold f
          rw [indicator_of_mem he]
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum (fun n => (hf n).aemeasurable), ENNReal.ofReal_add (hw L) hs,
          ENNReal.ofReal_tsum_of_nonneg hn hg]
        apply add_le_add_right
        apply ENNReal.tsum_le_tsum
        intro n
        unfold f
        rw [lintegral_indicator_const (hA n)]
        have ht := ENNReal.ofReal_le_ofReal (h n)
        rwa [ENNReal.ofReal_mul (hw n), ofReal_measureReal] at ht
  have hnn : 0 ≤ᵐ[P] (fun ω => w (lastEvent A L ω)) := ae_of_all _ fun _ => hw _
  have hi : Integrable (fun ω => w (lastEvent A L ω)) P :=
    ⟨((measurable_of_countable w).comp (measurable_lastEvent A L hA)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hw L) hs)).mp hb

end QuantumPercolation
