import QuantumPercolation.ScaleTest

/-! Removing the common eigenspaces at a free coordinate. -/

namespace QuantumPercolation
open Matrix Finite
open scoped InnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K M R : Matrix ι ι ℝ} {O A : Set ι} {a y g : ι → ℝ}
  {U : Submodule ℝ (EuclideanSpace ℝ ι)}

theorem common_gram_zero (ha : ∀ i ∈ O, a i = 1) {x : ι} (hx : x ∈ A)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ commonSpace K O A) :
    ((K * diagonal (Real.sqrt ∘ a)) *ᵥ ⇑u) x = 0 := by
  let f := (EuclideanSpace.projₗ x).comp (K * diagonal (Real.sqrt ∘ a)).toEuclideanLin
  suffices h : commonSpace K O A ≤ LinearMap.ker f from LinearMap.mem_ker.mp (h hu)
  apply iSup_le
  intro t v hv
  apply LinearMap.mem_ker.mpr
  change ((K * diagonal (Real.sqrt ∘ a)) *ᵥ ⇑v) x = 0
  have hdiag : diagonal (Real.sqrt ∘ a) *ᵥ ⇑v = ⇑v := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ O
    · simp [ha i hi]
    · simp [hv.1 i hi]
  rw [← mulVec_mulVec, hdiag]
  exact hv.2.2 x hx

theorem projected_exact (h : IsProjectedInverse U M R) (he : M *ᵥ y = g)
    (hy : WithLp.toLp 2 y ∈ Uᗮ) : y = R *ᵥ g := by
  subst g
  have hp := h.1 (WithLp.toLp 2 y)
  rw [Submodule.starProjection_eq_self_iff.mpr hy] at hp
  exact congrArg (fun v : EuclideanSpace ℝ ι => ⇑v) hp.symm

theorem projected_gram_row (h : IsProjectedInverse (commonSpace K O A) M R)
    (he : M *ᵥ y = g) (ha : ∀ i ∈ O, a i = 1) {x : ι}
    (hx : x ∈ A ∨ WithLp.toLp 2 y ∈ (commonSpace K O A)ᗮ) :
    ((K * diagonal (Real.sqrt ∘ a)) *ᵥ y) x =
      ((K * diagonal (Real.sqrt ∘ a)) *ᵥ (R *ᵥ g)) x := by
  rcases hx with hx|hy
  · subst g
    have hu := Submodule.sub_starProjection_mem_orthogonal
      (K := (commonSpace K O A)ᗮ) (WithLp.toLp 2 y)
    rw [Submodule.orthogonal_orthogonal,← h.1] at hu
    have hz := common_gram_zero ha hx hu
    change ((K * diagonal (Real.sqrt ∘ a)) *ᵥ (y - R *ᵥ (M *ᵥ y))) x = 0 at hz
    rw [mulVec_sub,Pi.sub_apply] at hz
    exact sub_eq_zero.mp hz
  · rw [projected_exact h he hy]

end QuantumPercolation
