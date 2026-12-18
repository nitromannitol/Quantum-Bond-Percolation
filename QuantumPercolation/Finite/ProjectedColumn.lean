import QuantumPercolation.Finite.ProjectionLocality

/-! The two equations for a projected resolvent column. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Both projected inverse identities are matrix identities. The
resolvent range lies in the retained space. -/
theorem projectedInverse_matrix_identities {U : Submodule ℝ (EuclideanSpace ℝ ι)}
    {M S : Matrix ι ι ℝ} (h : IsProjectedInverse U M S) :
    S * M = complementaryProjectionMatrix U ∧
    M * S = complementaryProjectionMatrix U ∧ complementaryProjectionMatrix U * S = S := by
  let P := complementaryProjectionMatrix U
  have hSM : S * M = P := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, toEuclideanLin_complementaryProjectionMatrix]
    apply LinearMap.ext
    exact h.1
  have hMS : M * S = P := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, toEuclideanLin_complementaryProjectionMatrix]
    apply LinearMap.ext
    exact h.2.1
  have hSP : S * P = S := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, toEuclideanLin_complementaryProjectionMatrix]
    apply LinearMap.ext
    intro v
    have hv := Uᗮ.sub_starProjection_mem_orthogonal v
    rw [Submodule.orthogonal_orthogonal] at hv
    have hz := h.2.2 (v - Uᗮ.starProjection v) hv
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  refine ⟨hSM, hMS, ?_⟩
  change P * S = S
  rw [← hSM, Matrix.mul_assoc, hMS, hSP]

/-- A resolvent column solves the projected source equation and itself
is in the retained space. -/
theorem projectedInverse_column {U : Submodule ℝ (EuclideanSpace ℝ ι)}
    {M S : Matrix ι ι ℝ} (h : IsProjectedInverse U M S) (y : ι) :
    let g := S *ᵥ Pi.single y 1
    let P := complementaryProjectionMatrix U
    M *ᵥ g = P *ᵥ Pi.single y 1 ∧ P *ᵥ g = g ∧ WithLp.toLp 2 g ∈ Uᗮ := by
  dsimp only
  obtain ⟨_, hMS, hPS⟩ := projectedInverse_matrix_identities h
  have he : M *ᵥ (S *ᵥ Pi.single y 1) = complementaryProjectionMatrix U *ᵥ Pi.single y 1 := by
    rw [Matrix.mulVec_mulVec, hMS]
  have hp : complementaryProjectionMatrix U *ᵥ (S *ᵥ Pi.single y 1) = S *ᵥ Pi.single y 1 := by
    rw [Matrix.mulVec_mulVec, hPS]
  refine ⟨he, hp, ?_⟩
  have hmem := Uᗮ.starProjection_apply_mem (WithLp.toLp 2 (S *ᵥ Pi.single y 1))
  have hproj : (complementaryProjectionMatrix U).toEuclideanLin
      (WithLp.toLp 2 (S *ᵥ Pi.single y 1)) = Uᗮ.starProjection (WithLp.toLp 2 (S *ᵥ Pi.single y 1)) := by
    rw [toEuclideanLin_complementaryProjectionMatrix]
    rfl
  rw [← hproj, Matrix.toLpLin_apply] at hmem
  change WithLp.toLp 2 (complementaryProjectionMatrix U *ᵥ (S *ᵥ Pi.single y 1)) ∈ Uᗮ at hmem
  rw [hp] at hmem
  exact hmem

end QuantumPercolation.Finite
