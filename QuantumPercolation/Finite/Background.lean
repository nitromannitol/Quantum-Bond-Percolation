import QuantumPercolation.Finite.Incidence
import Mathlib.RingTheory.Algebraic.Basic

/-! Invertibility of the background block from the free-field estimate
and integer endpoint matrices. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

/-- Every transcendental level is in the resolvent set of an integer
matrix viewed over the reals. -/
theorem isUnit_shift_of_transcendental (M : Matrix e e ℤ) {t : ℝ} (ht : Transcendental ℤ t) :
    IsUnit (t • (1 : Matrix e e ℝ) - M.map (Int.castRingHom ℝ)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply ht
  refine ⟨M.charpoly, M.charpoly_monic.ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  change ((M.charpoly.map (Int.castRingHom ℝ)).eval t) = 0
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  exact h

/-- If a background kernel vector has vanishing free field, it lies in
the kernel of the frozen matrix. Thus invertibility of the frozen matrix
already excludes a background kernel under this field estimate. -/
theorem isUnit_sub_evenSquare_of_free_field_zero (H : Matrix e e ℝ) (B : Matrix e o ℝ)
    (a : o → ℝ) (hH : IsUnit H)
    (hfield : ∀ v, (H - evenSquare B a) *ᵥ v = 0 → B.transpose *ᵥ v = 0) :
    IsUnit (H - evenSquare B a) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (H - evenSquare B a).toLin'
  rw [← LinearMap.ker_eq_bot, Matrix.ker_toLin'_eq_bot_iff]
  intro v hv
  have hf := hfield v hv
  exact Matrix.mulVec_injective_of_isUnit hH (by
    rw [Matrix.mulVec_zero]
    rwa [Matrix.sub_mulVec, evenSquare, ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_zero,
      sub_zero] at hv)

end QuantumPercolation.Finite
