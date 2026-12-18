import QuantumPercolation.CellResidual

/-! Real finite matrix of the compressed odd operator. -/

namespace QuantumPercolation
open ContinuousLinearMap LatticeProb
open scoped InnerProductSpace Matrix
noncomputable section
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d))

theorem adjacency_im_zero {u : Site d → ℂ} (h : ∀ x, (u x).im = 0) (x : Site d) :
    (adjacency ω u x).im = 0 := by
  rw [adjacency, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs <;> simp [h]

theorem boxOperator_entry_im (x y : Q) : (boxOperator ω Q (delta y) x).im = 0 := by
  rw [boxOperator, comp_apply, comp_apply, collectSites_apply, extendSites_delta,
    cellOperator_apply, extendSites_delta]
  apply adjacency_im_zero
  apply adjacency_im_zero
  intro z
  simp only [delta, lp.coeFn_single, Pi.single_apply]
  split <;> simp

def boxMatrix : Matrix Q Q ℝ := Matrix.of fun x y => (boxOperator ω Q (delta y) x).re

theorem boxMatrix_entry (x y : Q) :
    (boxMatrix ω Q x y : ℂ) = boxOperator ω Q (delta y) x := by
  apply Complex.ext
  · rfl
  · exact (boxOperator_entry_im ω Q x y).symm

theorem boxMatrix_symmetric : (boxMatrix ω Q).IsHermitian := by
  have h : adjoint (boxOperator ω Q) = boxOperator ω Q := boxOperator_selfAdjoint ω Q
  ext x y
  change (boxOperator ω Q (delta x) y).re = (boxOperator ω Q (delta y) x).re
  rw [← inner_delta, ← inner_delta x, ← h, adjoint_inner_right, h]
  exact inner_re_symm (𝕜 := ℂ) _ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def asWave : EuclideanSpace ℝ ι →ₗ[ℝ] Waves ι where
  toFun u := ∑ i, (u i : ℂ) • delta i
  map_add' := by
    intro u v
    simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro r u
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((r * u i : ℝ) : ℂ) • delta i = r • ((u i : ℂ) • delta i)
    rw [Complex.ofReal_mul, mul_smul]
    apply lp.ext
    funext j
    change (r : ℂ) • (((u i : ℂ) • delta i) j) = r • (((u i : ℂ) • delta i) j)
    exact Complex.coe_smul _ _

theorem asWave_apply (u : EuclideanSpace ℝ ι) (i : ι) :
    asWave u i = (u i : ℂ) := by
  change (∑ j, (u j : ℂ) • delta j : Waves ι) i = _
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp [delta, Pi.single_apply]

theorem boxMatrix_action (u : EuclideanSpace ℝ Q) (x : Q) :
    boxOperator ω Q (asWave u) x = ((boxMatrix ω Q *ᵥ ⇑u) x : ℂ) := by
  change boxOperator ω Q (∑ j, (u j : ℂ) • delta j) x = _
  simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, boxMatrix_entry, mul_comm]

end
end QuantumPercolation
