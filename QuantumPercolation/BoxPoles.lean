import QuantumPercolation.BoxLevels
import QuantumPercolation.SpectralEstimate

/-! The pole set of the actual finite box, without repeated levels or
removable singularities. -/

namespace QuantumPercolation
open scoped Classical
noncomputable section
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d)) (x : Q)

def extendedLevel (t : ℝ) := extendSites (boxInclusion Q) (boxLevel ω Q x t)

def boxTrace (t : ℝ) (j : innerBoundary Q) : ℝ :=
  (extendedLevel ω Q x t j.val).re

theorem boxTrace_cast (t : ℝ) (j : innerBoundary Q) :
    (boxTrace ω Q x t j : ℂ) = extendedLevel ω Q x t j.val := by
  let y : Q := ⟨j.val, ((mem_innerBoundary _ _).mp j.property).1⟩
  unfold boxTrace extendedLevel
  change ((extendSites (boxInclusion Q) (boxLevel ω Q x t) (boxInclusion Q y)).re : ℂ) =
    extendSites (boxInclusion Q) (boxLevel ω Q x t) (boxInclusion Q y)
  rw [extendSites_apply, boxLevel, asWave_apply, Complex.ofReal_re]

def visible (t : ℝ) := ∃ j, boxTrace ω Q x t j ≠ 0

def boxPoles := (levels (boxMatrix_symmetric ω Q)).filter (visible ω Q x)
def removable := (levels (boxMatrix_symmetric ω Q)).filter (fun t => ¬ visible ω Q x t)
def boxPolynomial (τ : ℝ) := boundaryPolynomial (boxPoles ω Q x) (boxTrace ω Q x) τ

theorem degree_boxPolynomial (τ : ℝ) : (boxPolynomial ω Q x τ).natDegree ≤ 2 * Q.card := by
  refine (degree_boundaryPolynomial _ _ _).trans (Nat.mul_le_mul_left 2 ?_)
  refine (Finset.card_filter_le _ _).trans ((card_levels _).trans ?_)
  exact le_of_eq (Fintype.card_coe Q)

theorem extendedLevel_residual (t : ℝ) :
    cellOperator ω (extendedLevel ω Q x t) - (t : ℂ) • extendedLevel ω Q x t =
      ∑ j, (boxTrace ω Q x t j : ℂ) • exteriorColumn ω Q j.val := by
  simp only [boxTrace_cast]
  exact box_eigen_residual ω Q _ _ (boxLevel_eigen ω Q x t)

theorem removable_eigen {t : ℝ} (ht : t ∈ removable ω Q x) :
    cellOperator ω (extendedLevel ω Q x t) = (t : ℂ) • extendedLevel ω Q x t := by
  apply sub_eq_zero.mp
  rw [extendedLevel_residual]
  apply Finset.sum_eq_zero
  intro j _
  have hz : boxTrace ω Q x t j = 0 :=
    by_contra fun h => (Finset.mem_filter.mp ht).2 ⟨j,h⟩
  rw [hz, Complex.ofReal_zero, zero_smul]

theorem split_extendedLevel (g : ℝ → Waves (CellIndex d)) :
    (∑ t : boxPoles ω Q x, g t.val) + ∑ t : removable ω Q x, g t.val =
      ∑ t ∈ levels (boxMatrix_symmetric ω Q), g t := by
  refine (congrArg₂ (· + ·) (Finset.sum_attach (boxPoles ω Q x) g)
    (Finset.sum_attach (removable ω Q x) g)).trans ?_
  exact Finset.sum_filter_add_sum_filter_not _ _ _

theorem sum_extendedLevel :
    (∑ t : boxPoles ω Q x, extendedLevel ω Q x t.val) +
      ∑ t : removable ω Q x, extendedLevel ω Q x t.val = delta x.val := by
  rw [split_extendedLevel]
  unfold extendedLevel
  rw [← map_sum, sum_boxLevel, extendSites_delta]
  rfl

end
end QuantumPercolation
