import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! Quantitative row estimates using only two range-one losses. -/

namespace QuantumPercolation
open Matrix
variable {ι : Type} [Fintype ι] {K : Matrix ι ι ℝ} {v : ι → ℝ}
  {Γ c b m r C D p q H : ℝ}

theorem scaled_row {i : ι} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hk : ∀ j, 0 ≤ K i j) (hs : ∑ j, K i j ≤ Γ)
    (hv : ∀ j, K i j ≠ 0 → c * |v j| ≤ b) :
    c * |(K *ᵥ v) i| ≤ Γ * b := by
  rw [Matrix.mulVec,dotProduct]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hs hb))
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : K i j = 0
  · simp [hj]
  rw [abs_mul, abs_of_nonneg (hk j),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hv j hj) (hk j)

theorem boundary_weight (hm : 0 ≤ m) (hr : r ≤ m) (hr₀ : 0 ≤ r)
    (hd : H ≤ D) (ht : D ≤ C + 2) (hp : p - q ≤ D) :
    Real.exp (r*p) * Real.exp (b - m*C) ≤
      Real.exp (b + 2*m - (m-r)*H) * Real.exp (r*q) := by
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp hr₀,mul_le_mul_of_nonneg_left ht hm,
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hr)]

theorem boundary_weight_apply {R w Z : ℝ} (hm : 0 ≤ m) (hr : r ≤ m) (hr₀ : 0 ≤ r)
    (hd : H ≤ D) (ht : D ≤ C + 2) (hp : p - q ≤ D) (hk : |R| ≤ Real.exp (b - m*C))
    (hw : Real.exp (r*q) * |w| ≤ Z) :
    Real.exp (r*p) * |R| * |w| ≤ Real.exp (b + 2*m - (m-r)*H) * Z := by
  have h := (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans
    (boundary_weight hm hr hr₀ hd ht hp)
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg w)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le)

end QuantumPercolation
