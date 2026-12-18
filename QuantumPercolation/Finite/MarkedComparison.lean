import QuantumPercolation.Finite.BackgroundIndex
import QuantumPercolation.Finite.SignedFields

/-! The count comparison including restoration of the exceptional columns,
and the strict crossing calculation when the endpoint is invertible. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

variable {e o g : Type*} [Fintype e] [Fintype o] [Fintype g]
  [DecidableEq e] [DecidableEq o] [DecidableEq g]

/-- The change of activations along the marked-versus-tail interpolation. -/
def signedActivation (mark tail : Finset o) : o → ℝ :=
  fun i => (if i ∈ mark then 1 else 0) - (if i ∈ tail then 1 else 0)

/-- Compare the restored counts using the sign and constant background
index along the affine interpolation. -/
theorem strictCountAbove_restore_signed_mono (M : Matrix e e ℝ) (B : Matrix e o ℝ)
    (R : Matrix e g ℝ) (mark tail : Finset o) (t : ℝ) {η : ℝ} (hη : η < 1)
    (hunit : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsUnit
      (t • (1 : Matrix e e ℝ) - M - s • evenSquare B (signedActivation mark tail)))
    (hherm : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (t • (1 : Matrix e e ℝ) - M - s • evenSquare B (signedActivation mark tail)).IsHermitian)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u : g → ℝ,
      let v := B.transpose *ᵥ ((t • (1 : Matrix e e ℝ) - M -
        s • evenSquare B (signedActivation mark tail))⁻¹ *ᵥ (R *ᵥ u))
      ∑ i ∈ tail, (v i) ^ 2 ≤ η * ∑ i ∈ mark, (v i) ^ 2) :
    strictCountAbove (M + R * R.transpose) t ≤
      strictCountAbove (M + evenSquare B (signedActivation mark tail) + R * R.transpose) t := by
  let V := evenSquare B (signedActivation mark tail)
  let A := t • (1 : Matrix e e ℝ) - M
  have hsign (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : g → ℝ) :
      0 ≤ V.toQuadraticForm' ((A - s • V)⁻¹ *ᵥ (R *ᵥ u)) := by
    unfold V signedActivation
    rw [evenSquare_signed_quadratic]
    exact (signed_square_nonneg_and_eq_zero mark tail _ hη (hfield s hs u)).1
  have hschur := strictCountAbove_schur_mono_of_field A V R hunit hherm hsign
  have hn0 := negativeIndex_affine_eq_endpoints A V hunit hherm
  have hA₀ : IsUnit A := by simpa [A, V] using hunit 0 (by norm_num)
  have hA₁ : IsUnit (A - V) := by simpa [A, V] using hunit 1 (by norm_num)
  have hHerm₀ : A.IsHermitian := by simpa [A, V] using hherm 0 (by norm_num)
  have hHerm₁ : (A - V).IsHermitian := by simpa [A, V] using hherm 1 (by norm_num)
  have hshift : t • (1 : Matrix e e ℝ) - (M + V) = A - V := by
    rw [← sub_sub]
  letI : Invertible (t • (1 : Matrix e e ℝ) - M) := Classical.choice hA₀.nonempty_invertible
  letI : Invertible (t • (1 : Matrix e e ℝ) - (M + V)) :=
    Classical.choice (hshift.symm ▸ hA₁).nonempty_invertible
  change strictCountAbove (M + R * R.transpose) t ≤ strictCountAbove (M + V + R * R.transpose) t
  rw [strictCountAbove_add_mul_transpose M R t hHerm₀,
    strictCountAbove_add_mul_transpose (M + V) R t (hshift.symm ▸ hHerm₁), hshift]
  exact Nat.add_le_add (show strictCountAbove M t ≤ strictCountAbove (M + V) t from by
    unfold strictCountAbove
    rw [hshift]
    exact hn0.le) hschur

omit [DecidableEq g] in
/-- Vanishing of the derivative on a restored kernel vector would force
both marked and tail fields to vanish. The vector would then already
belong to the kernel at the invertible initial endpoint. -/
theorem signed_quadratic_pos_on_restored_kernel (A : Matrix e e ℝ)
    (B : Matrix e o ℝ) (R : Matrix e g ℝ) (mark tail : Finset o) (s : ℝ)
    {η : ℝ} (hη : η < 1)
    (hunit : IsUnit (A - s • evenSquare B (signedActivation mark tail)))
    (hstart : IsUnit (A - R * R.transpose))
    (hfield : ∀ u : g → ℝ,
      let v := B.transpose *ᵥ ((A - s • evenSquare B (signedActivation mark tail))⁻¹ *ᵥ (R *ᵥ u))
      ∑ i ∈ tail, (v i) ^ 2 ≤ η * ∑ i ∈ mark, (v i) ^ 2)
    {w : e → ℝ} (hw : w ≠ 0)
    (hker : (A - s • evenSquare B (signedActivation mark tail) - R * R.transpose) *ᵥ w = 0) :
    0 < (evenSquare B (signedActivation mark tail)).toQuadraticForm' w := by
  let V := evenSquare B (signedActivation mark tail)
  let H := A - s • V
  let u := R.transpose *ᵥ w
  have hHw : H *ᵥ w = R *ᵥ u := by
    change H *ᵥ w = R *ᵥ (R.transpose *ᵥ w)
    rw [Matrix.mulVec_mulVec]
    have hker' : (H - R * R.transpose) *ᵥ w = 0 := hker
    rw [Matrix.sub_mulVec] at hker'
    exact sub_eq_zero.mp hker'
  have hw' : H⁻¹ *ᵥ (R *ᵥ u) = w := by
    rw [← hHw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hf := hfield u
  change ∑ i ∈ tail, ((B.transpose *ᵥ (H⁻¹ *ᵥ (R *ᵥ u))) i) ^ 2 ≤
    η * ∑ i ∈ mark, ((B.transpose *ᵥ (H⁻¹ *ᵥ (R *ᵥ u))) i) ^ 2 at hf
  rw [hw'] at hf
  obtain ⟨hnonneg, hz⟩ := signed_square_nonneg_and_eq_zero mark tail _ hη hf
  unfold signedActivation
  rw [evenSquare_signed_quadratic]
  apply lt_of_le_of_ne hnonneg
  intro he
  have hfield_zero := hz he.symm
  have hVw : V *ᵥ w = 0 := by
    rw [show V = B * diagonal (signedActivation mark tail) * B.transpose from rfl,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hd : diagonal (signedActivation mark tail) *ᵥ (B.transpose *ᵥ w) = 0 := by
      funext i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : i ∈ mark ∪ tail
      · simp [hfield_zero i hi]
      · have hm : i ∉ mark := fun h => hi (Finset.mem_union_left _ h)
        have ht : i ∉ tail := fun h => hi (Finset.mem_union_right _ h)
        simp [signedActivation, hm, ht]
    rw [hd, Matrix.mulVec_zero]
  apply hw
  apply Matrix.mulVec_injective_of_isUnit hstart
  rw [Matrix.mulVec_zero]
  have hend : (A - R * R.transpose) *ᵥ w = H *ᵥ w - R *ᵥ u := by
    dsimp [H, u]
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hVw, ← Matrix.mulVec_mulVec]
  rw [hend, hHw, sub_self]

end QuantumPercolation.Finite
