import QuantumPercolation.FieldMax
import QuantumPercolation.Finite.Bounds

/-! Changing the free activations produces a source supported through
the changed columns. All field rows retain the full parent. -/

namespace QuantumPercolation
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (t : ℝ)

def fieldResidual (a v : ι → ℝ) : ι → ℝ :=
  t • v - K *ᵥ (a * v)

theorem fieldResidual_sub {a a' w u : ι → ℝ}
    (h : fieldResidual K t a' u = fieldResidual K t a w) :
    fieldResidual K t a' (u - w) = K *ᵥ ((a' - a) * w) := by
  unfold fieldResidual at *
  rw [smul_sub, mul_sub, mulVec_sub, sub_mul, mulVec_sub]
  exact sub_eq_iff_eq_add.mp h ▸ (by abel)

variable {Q W D : Finset ι} {a a' w u : ι → ℝ} {Γ : ℝ}

theorem fieldResidual_diff_bound [DecidableEq ι]
    (hK : ∀ i j, 0 ≤ K i j) (hΓ : 0 ≤ Γ) (hrow : ∀ i, ∑ j, K i j ≤ Γ)
    (hnear : ∀ i ∈ Q, ∀ j, K i j ≠ 0 → j ∈ W)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (ha' : ∀ i, a' i ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ i ∉ D, a' i = a i)
    (h : fieldResidual K t a' u = fieldResidual K t a w) :
    fieldMax Q (fieldResidual K t a' (u - w)) ≤ Γ * fieldMax (D ∩ W) w := by
  rw [fieldResidual_sub K t h]
  have hp := fieldMax_nonneg (D ∩ W) w
  apply fieldMax_le (mul_nonneg hΓ hp)
  intro i hi
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i) hp)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (hK i j)]
  by_cases hzero : K i j = 0
  · simp [hzero]
  apply mul_le_mul_of_nonneg_left _ (hK i j)
  rw [Pi.mul_apply,Pi.sub_apply,abs_mul]
  by_cases hj : j ∈ D
  · have hle : |a' j - a j| ≤ 1 := by
      have h₁ := ha j
      have h₂ := ha' j
      rw [Set.mem_Icc] at h₁ h₂
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans
      (le_fieldMax w (Finset.mem_inter.mpr ⟨hj,hnear i hi j hzero⟩))
  · simpa [hd j hj] using hp

end QuantumPercolation
