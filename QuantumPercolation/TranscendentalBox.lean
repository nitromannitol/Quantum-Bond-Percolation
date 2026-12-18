import QuantumPercolation.BoxRecord
import QuantumPercolation.Finite.Background

/-! Integrality of the finite odd compression and the resulting point
evaluation bound on the entire eigenspace at a transcendental energy. -/

namespace QuantumPercolation
open Matrix Set
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d))

def boxIntegerMatrix : Matrix Q Q ℤ :=
  let B := Finite.starIncidenceInt (Finite.oddCellSet Q) (Finite.configStars ω)
  (B.transpose * B).submatrix (Finite.oddCellEquiv Q) (Finite.oddCellEquiv Q)

theorem cast_boxIntegerMatrix :
    (boxIntegerMatrix ω Q).map (Int.castRingHom ℝ) = boxMatrix ω Q := by
  rw [Finite.boxMatrix_eq_starGram, ← Finite.starGram_map_int]
  rfl

theorem transcendental_not_level {z : ℝ} (hz : Transcendental ℚ z) :
    z ∉ levels (boxMatrix_symmetric ω Q) := by
  have hZ : Transcendental ℤ z :=
    hz.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hu := Finite.isUnit_shift_of_transcendental (boxIntegerMatrix ω Q) hZ
  rw [cast_boxIntegerMatrix] at hu
  intro h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  have hn := spectrum.mem_iff.mp ((boxMatrix_symmetric ω Q).eigenvalues_mem_spectrum_real i)
  rw [Algebra.algebraMap_eq_smul_one] at hn
  exact hn hu

theorem Resolution.eigen_entry_le {ι : Type} [DecidableEq ι]
    {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T) {z : ℝ} (x : ι)
    {u : Waves ι} (hu : u ∈ Module.End.eigenspace T.toLinearMap (z : ℂ)) :
    ‖u x‖ ≤ ‖S.proj {z} (measurableSet_singleton z) (delta x)‖ * ‖u‖ := by
  have he : S.proj {z} (measurableSet_singleton z) u = u := by
    rw [← S.singleton_range] at hu
    obtain ⟨v,rfl⟩ := hu
    exact S.proj_proj _ _ _ _ Subset.rfl v
  rw [← inner_delta]
  conv_lhs => rw [← he, S.proj_inner]
  exact norm_inner_le_norm _ _

theorem transcendental_box_le (x : Q) (S : Resolution (cellOperator ω))
    {z a b τ : ℝ} (hz : Transcendental ℚ z) (hτ : 0 ≤ τ)
    (hgood : z ∈ Icc a b \ polynomialBad a b (boxPolynomial ω Q x τ))
    {u : Waves (CellIndex d)}
    (hu : u ∈ Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ)) :
    ‖u x.val‖ ≤ (innerBoundary Q).card * (τ * gammaTop d) * ‖u‖ := by
  have he := (singleton_approximation ω Q x S hτ hgood).2.2
  rw [extendedLevel_eq_zero ω Q x (transcendental_not_level ω Q hz), sub_zero] at he
  exact (S.eigen_entry_le x.val hu).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end
end QuantumPercolation
