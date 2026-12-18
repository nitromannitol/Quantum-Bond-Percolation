import Mathlib.Analysis.Matrix.Spectrum

/-! Finite spectral identities used for the two parity blocks and for a single
activation change in Sections 2 and 6. -/

namespace QuantumPercolation.Finite

open LinearMap Module.End InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a nonzero eigenspace, the rectangular map identifies the two Gram
eigenspaces. The inverse is the adjoint divided by the eigenvalue. -/
noncomputable def gramEigenspaceEquiv (C : E →ₗ[ℝ] F) {t : ℝ} (ht : t ≠ 0) :
    eigenspace (C.adjoint.comp C) t ≃ₗ[ℝ] eigenspace (C.comp C.adjoint) t where
  toFun x := ⟨C x, mem_eigenspace_iff.mpr (by
    have hx := mem_eigenspace_iff.mp x.property
    change C (C.adjoint (C x)) = t • C (x : E)
    rw [show C.adjoint (C x) = t • (x : E) from hx, map_smul])⟩
  invFun y := ⟨t⁻¹ • C.adjoint y, mem_eigenspace_iff.mpr (by
    have hy := mem_eigenspace_iff.mp y.property
    change C.adjoint (C (t⁻¹ • C.adjoint y)) = t • (t⁻¹ • C.adjoint y)
    rw [map_smul, map_smul, show C (C.adjoint y) = t • (y : F) from hy,
      map_smul, smul_smul, smul_smul, inv_mul_cancel₀ ht, mul_inv_cancel₀ ht])⟩
  left_inv x := by
    apply Subtype.ext
    change t⁻¹ • C.adjoint (C x) = (x : E)
    rw [show C.adjoint (C x) = t • (x : E) from mem_eigenspace_iff.mp x.property,
      smul_smul, inv_mul_cancel₀ ht, one_smul]
  right_inv y := by
    apply Subtype.ext
    change C (t⁻¹ • C.adjoint y) = (y : F)
    rw [map_smul, show C (C.adjoint y) = t • (y : F) from mem_eigenspace_iff.mp y.property,
      smul_smul, inv_mul_cancel₀ ht, one_smul]
  map_add' x y := Subtype.ext (C.map_add (x : E) (y : E))
  map_smul' s x := Subtype.ext (C.map_smul s (x : E))

theorem finrank_eigenspace_gram_eq (C : E →ₗ[ℝ] F) {t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℝ (eigenspace (C.adjoint.comp C) t) =
      Module.finrank ℝ (eigenspace (C.comp C.adjoint) t) :=
  (gramEigenspaceEquiv C ht).finrank_eq

omit [FiniteDimensional ℝ E] in
/-- If a rank-one increment couples to an existing eigenspace, the new
eigenspace at that energy is exactly the kernel of the coupling there. -/
theorem eigenspace_add_rankOne_eq_inf_ker {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    {b v : E} {t : ℝ} (hv : v ∈ eigenspace A t) (hb : ⟪b, v⟫_ℝ ≠ 0) :
    eigenspace (A + (rankOne ℝ b b).toLinearMap) t =
      eigenspace A t ⊓ (innerSL ℝ b).toLinearMap.ker := by
  ext x
  have hAv := mem_eigenspace_iff.mp hv
  simp only [Submodule.mem_inf, mem_eigenspace_iff]
  change (A x + ⟪b, x⟫_ℝ • b = t • x) ↔
    A x = t • x ∧ ⟪b, x⟫_ℝ = 0
  constructor
  · intro hx
    have hp := congrArg (fun y : E => ⟪v, y⟫_ℝ) hx
    rw [inner_add_right, inner_smul_right, inner_smul_right, ← hA, hAv,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm b v] at hp
    have hz : ⟪b, x⟫_ℝ * ⟪b, v⟫_ℝ = 0 := by linarith
    have hc := (mul_eq_zero.mp hz).resolve_right hb
    exact ⟨by simpa [hc] using hx, hc⟩
  · rintro ⟨hx, hc⟩
    simp [hx, hc]

/-- Coupling to an eigenspace strictly decreases its multiplicity. -/
theorem finrank_eigenspace_add_rankOne_lt {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    {b v : E} {t : ℝ} (hv : v ∈ eigenspace A t) (hb : ⟪b, v⟫_ℝ ≠ 0) :
    Module.finrank ℝ (eigenspace (A + (rankOne ℝ b b).toLinearMap) t) <
      Module.finrank ℝ (eigenspace A t) := by
  rw [eigenspace_add_rankOne_eq_inf_ker hA hv hb]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  have h : v ∈ eigenspace A t ⊓ (innerSL ℝ b).toLinearMap.ker := heq.symm ▸ hv
  exact hb h.2

/-- Equal multiplicities before and after the update force the updating
column to be orthogonal to every old eigenvector at that energy. -/
theorem inner_eq_zero_of_finrank_eigenspace_add_rankOne_eq
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) {b v : E} {t : ℝ}
    (hv : v ∈ eigenspace A t)
    (hcount : Module.finrank ℝ (eigenspace (A + (rankOne ℝ b b).toLinearMap) t) =
      Module.finrank ℝ (eigenspace A t)) :
    ⟪b, v⟫_ℝ = 0 := by
  by_contra hb
  exact (finrank_eigenspace_add_rankOne_lt hA hv hb).ne hcount

end QuantumPercolation.Finite
