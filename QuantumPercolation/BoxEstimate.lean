import QuantumPercolation.BoxPoles
import QuantumPercolation.SpectralSplit
import QuantumPercolation.BoundarySize

/-! Spectral estimates for actual odd boxes (§3.2). -/

namespace QuantumPercolation
open Set
noncomputable section

variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d)) (x : Q)
  {a b τ : ℝ} {f : ℝ → ℂ}

def finiteColumn (f : ℝ → ℂ) :=
  ∑ t ∈ levels (boxMatrix_symmetric ω Q), f t • extendedLevel ω Q x t

theorem finiteColumn_zero (f : ℝ → ℂ) {y : CellIndex d} (hy : y ∉ Q) :
    finiteColumn ω Q x f y = 0 := by
  rw [finiteColumn, ← inner_delta, inner_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [inner_smul_right, inner_delta, extendedLevel, boxExtension_zero _ _ hy, mul_zero]

variable (S : Resolution (cellOperator ω))
include S

theorem box_error (hτ : 0 ≤ τ)
    (hf : Admissible (Icc a b \ polynomialBad a b (boxPolynomial ω Q x τ)) f) :
    ‖S.apply f hf.bounded (delta x.val) - finiteColumn ω Q x f‖ ≤
      (innerBoundary Q).card * (τ * gammaTop d) := by
  classical
  have h := S.boundary_error (s := boxPoles ω Q x) (v := boxTrace ω Q x)
    (fun i => extendedLevel ω Q x i.val)
    (fun i : removable ω Q x => extendedLevel ω Q x i.val)
    Subtype.val (fun j => exteriorColumn ω Q j.val) hτ (fun _ h => (Finset.mem_filter.mp h).2)
    (fun i => extendedLevel_residual ω Q x i.val) (fun i => removable_eigen ω Q x i.property) hf
  rw [sum_extendedLevel, split_extendedLevel ω Q x (fun t => f t • extendedLevel ω Q x t)] at h
  refine h.trans ((Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (norm_exteriorColumn_le ω Q j.val) hτ)).trans ?_)
  simp

theorem box_entry {y : CellIndex d} (hy : y ∉ Q) (hτ : 0 ≤ τ)
    (hf : Admissible (Icc a b \ polynomialBad a b (boxPolynomial ω Q x τ)) f) :
    ‖S.apply f hf.bounded (delta x.val) y‖ ≤ (innerBoundary Q).card * (τ * gammaTop d) := by
  have h := (lp.norm_apply_le_norm (by norm_num) _ y).trans (box_error ω Q x S hτ hf)
  change ‖S.apply f hf.bounded (delta x.val) y - finiteColumn ω Q x f y‖ ≤ _ at h
  rwa [finiteColumn_zero ω Q x f hy, sub_zero] at h

theorem disjoint_box_estimate (R : Finset (CellIndex d)) (y : R)
    (hQR : Disjoint Q R) (hτ : 0 ≤ τ)
    (hbad : Disjoint (polynomialBad a b (boxPolynomial ω Q x τ))
      (polynomialBad a b (boxPolynomial ω R y τ))) :
    S.envelope (Icc a b) x.val y.val ≤
      (innerBoundary Q).card * (τ * gammaTop d) + (innerBoundary R).card * (τ * gammaTop d) :=
  S.two_box_split (polynomialBad_closed _ _ _).measurableSet hbad _ _
    (fun _ hf => box_entry ω Q x S (Finset.disjoint_left.mp hQR.symm y.property) hτ hf)
    (fun _ hf => box_entry ω R y S (Finset.disjoint_left.mp hQR x.property) hτ hf)

end
end QuantumPercolation
