import QuantumPercolation.Finite.ProjectionLocality
import QuantumPercolation.Finite.Bounds

/-! The radial cut and its range-one commutator in the larger box. -/

namespace QuantumPercolation.Finite

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Retain sites at or beyond the radial threshold. -/
def radialCut (r : ι → ℕ) (b : ℕ) (i : ι) : ℝ := if b ≤ r i then 1 else 0

/-- The commutator of the shifted symmetric operator with the radial
cut. -/
def cutCommutator (D : Matrix ι ι ℝ) (r : ι → ℕ) (b : ℕ) : Matrix ι ι ℝ :=
  diagonal (radialCut r b) * D - D * diagonal (radialCut r b)

theorem shift_cut_commutator (D : Matrix ι ι ℝ) (r : ι → ℕ) (b : ℕ) (t : ℝ) :
    (t • (1 : Matrix ι ι ℝ) - D) * diagonal (radialCut r b) -
      diagonal (radialCut r b) * (t • (1 : Matrix ι ι ℝ) - D) =
      cutCommutator D r b := by
  unfold cutCommutator
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  abel

theorem cutCommutator_apply (D : Matrix ι ι ℝ) (r : ι → ℕ) (b : ℕ) (i j : ι) :
    cutCommutator D r b i j = (radialCut r b i - radialCut r b j) * D i j := by
  simp only [cutCommutator, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Each commutator row sees only coordinates within one radial unit
of the cut. Its Euclidean norm is bounded by the row sum times the
square root of the number of sites. -/
theorem norm_cutCommutator_mulVec_le (D : Matrix ι ι ℝ) (r : ι → ℕ) (b : ℕ)
    {Γ C : ℝ} (hΓ : 0 ≤ Γ) (hC : 0 ≤ C) (hrow : ∀ i, ∑ j, |D i j| ≤ Γ)
    (hrange : ∀ i j, D i j ≠ 0 → r i ≤ r j + 1 ∧ r j ≤ r i + 1)
    (g : ι → ℝ) (hg : ∀ j, b ≤ r j + 1 → r j ≤ b + 1 → |g j| ≤ C) :
    ‖WithLp.toLp 2 (cutCommutator D r b *ᵥ g)‖ ≤
      Real.sqrt (Fintype.card ι) * (Γ * C) := by
  have hterm (i j : ι) : |cutCommutator D r b i j * g j| ≤ |D i j| * C := by
    rw [cutCommutator_apply]
    by_cases hD : D i j = 0
    · simp [hD]
    obtain ⟨hij, hji⟩ := hrange i j hD
    unfold radialCut
    split_ifs with hi hj hj <;> simp only [sub_self, zero_mul, abs_zero, one_mul,
      zero_sub, sub_zero, neg_mul, abs_neg, abs_mul]
    · positivity
    · exact mul_le_mul_of_nonneg_left (hg j (by omega) (by omega)) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hg j (by omega) (by omega)) (abs_nonneg _)
    · positivity
  have hcoord (i : ι) : |(cutCommutator D r b *ᵥ g) i| ≤ Γ * C := by
    change |∑ j, cutCommutator D r b i j * g j| ≤ _
    calc
      _ ≤ ∑ j, |cutCommutator D r b i j * g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |D i j| * C := Finset.sum_le_sum fun j _ => hterm i j
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow i) hC
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : ι, (Γ * C)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = _ := by simp

/-- A cut retaining every coordinate coupled by the projection to x
leaves its projection row unchanged. -/
theorem radialCut_projection_apply (P : Matrix ι ι ℝ) (r : ι → ℕ) (b : ℕ)
    (g : ι → ℝ) (x : ι) (hP : ∀ j, P x j ≠ 0 → b ≤ r j) :
    (P *ᵥ (diagonal (radialCut r b) *ᵥ g)) x = (P *ᵥ g) x := by
  change (∑ j, P x j * (diagonal (radialCut r b) *ᵥ g) j) = ∑ j, P x j * g j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : P x j = 0
  · simp [hj]
  · rw [Matrix.mulVec_diagonal]
    simp [radialCut, hP j hj]

/-- Cutting beyond the projection radius kills the projected source
column. -/
theorem radialCut_source_eq_zero (P : Matrix ι ι ℝ) (r : ι → ℕ) (b : ℕ)
    (y : ι) (hP : ∀ i, b ≤ r i → P i y = 0) :
    diagonal (radialCut r b) *ᵥ (P *ᵥ Pi.single y 1) = 0 := by
  funext i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_diagonal]
  by_cases hi : b ≤ r i <;> simp [radialCut, hi, hP]

/-- The retained projection row of the cut column is exactly the
resolvent applied to its cut commutator, because the projected source
is removed. -/
theorem projected_cut_eq_commutator (D P S : Matrix ι ι ℝ) (t : ℝ)
    (r : ι → ℕ) (b : ℕ) (g : ι → ℝ) (y : ι)
    (hSP : S * (t • (1 : Matrix ι ι ℝ) - D) = P)
    (hg : (t • (1 : Matrix ι ι ℝ) - D) *ᵥ g = P *ᵥ Pi.single y 1)
    (hcut : diagonal (radialCut r b) *ᵥ (P *ᵥ Pi.single y 1) = 0) :
    P *ᵥ (diagonal (radialCut r b) *ᵥ g) = S *ᵥ (cutCommutator D r b *ᵥ g) := by
  let M := t • (1 : Matrix ι ι ℝ) - D
  let C := diagonal (radialCut r b)
  have he : M *ᵥ (C *ᵥ g) = cutCommutator D r b *ᵥ g + C *ᵥ (M *ᵥ g) := by
    rw [← shift_cut_commutator D r b t]
    change M *ᵥ (C *ᵥ g) = (M * C - C * M) *ᵥ g + C *ᵥ (M *ᵥ g)
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    abel
  calc
    _ = (S * M) *ᵥ (C *ᵥ g) := by rw [show S * M = P from hSP]
    _ = S *ᵥ (M *ᵥ (C *ᵥ g)) := (Matrix.mulVec_mulVec (C *ᵥ g) S M).symm
    _ = _ := by rw [he, show M *ᵥ g = P *ᵥ Pi.single y 1 from hg, show C *ᵥ (P *ᵥ Pi.single y 1) = 0 from hcut, add_zero]

end QuantumPercolation.Finite
