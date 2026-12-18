import QuantumPercolation.ScaleTest
import QuantumPercolation.Finite.CommonGeometry

/-! Locality of the complementary projection on a finite frozen set. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped InnerProductSpace

variable {ι c : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix of the orthogonal projection onto the retained space. -/
noncomputable def complementaryProjectionMatrix (U : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Matrix ι ι ℝ := Matrix.toEuclideanLin.symm Uᗮ.starProjection.toLinearMap

@[simp] theorem toEuclideanLin_complementaryProjectionMatrix
    (U : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (complementaryProjectionMatrix U).toEuclideanLin = Uᗮ.starProjection.toLinearMap :=
  LinearEquiv.apply_symm_apply _ _

theorem complementaryProjectionMatrix_apply (U : Submodule ℝ (EuclideanSpace ℝ ι)) (i j : ι) :
    complementaryProjectionMatrix U i j =
      (Uᗮ.starProjection (EuclideanSpace.single j 1)) i := by
  have he (M : Matrix ι ι ℝ) : (M.toEuclideanLin (EuclideanSpace.single j 1)) i = M i j := by
    simp [Matrix.toLpLin_apply, EuclideanSpace.single]
  rw [← he (complementaryProjectionMatrix U)]
  rw [toEuclideanLin_complementaryProjectionMatrix]
  rfl

/-- The projection of a unit coordinate onto a label decomposition
lies in that coordinate's own label subspace. -/
theorem commonSpace_starProjection_single_eq_of_labels
    {K : Matrix ι ι ℝ} {O A : Set ι} {label : ι → c}
    (hsplit : commonSpace K O A = ⨆ b, commonSpace K (O ∩ {i | label i = b}) A)
    (y : ι) :
    (commonSpace K O A).starProjection (EuclideanSpace.single y 1) =
      (commonSpace K (O ∩ {i | label i = label y}) A).starProjection (EuclideanSpace.single y 1) := by
  let V : c → Submodule ℝ (EuclideanSpace ℝ ι) := fun b => commonSpace K (O ∩ {i | label i = b}) A
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single y 1
  let v := (V (label y)).starProjection e
  have hv : v ∈ V (label y) := (V (label y)).starProjection_apply_mem e
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [hsplit]
    exact le_iSup V (label y) hv
  · rw [hsplit, ← Submodule.iInf_orthogonal]
    apply (Submodule.mem_iInf _).mpr
    intro b
    change e - v ∈ (V b)ᗮ
    by_cases hb : b = label y
    · subst b
      exact (V (label y)).sub_starProjection_mem_orthogonal e
    · apply Submodule.sub_mem
      · intro w hw
        have hz : w y = 0 := commonSpace_apply_eq_zero hw (fun h => hb h.2.symm)
        change inner ℝ w e = 0
        rw [show inner ℝ w e = w y by simp [e, EuclideanSpace.inner_single_right], hz]
      · intro w hw
        rw [inner_eq_zero_symm]
        apply commonSpace_isOrtho (K := K) (O := O ∩ {i | label i = b})
          (O' := O ∩ {i | label i = label y}) (A := A) (A' := A) _ hw v hv
        rw [Set.disjoint_left]
        intro i hi hi'
        exact hb (hi.2.symm.trans hi'.2)

/-- Projection entries vanish outside the old frozen-component
diameter, including free and inactive coordinates. -/
theorem complementaryProjectionMatrix_eq_zero_of_dist
    (K : Matrix ι ι ℝ) (dist : ι → ι → ℕ) (F O A : Set ι)
    (hO : O ⊆ F) (hself : ∀ x, dist x x = 0)
    (hsymm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hrange : ∀ i j, K i j ≠ 0 → dist i j ≤ 1)
    {D : ℕ} (hdiam : ∀ i ∈ F, ∀ j ∈ F,
      frozenLabel dist F i = frozenLabel dist F j → dist i j ≤ D)
    {i j : ι} (hfar : D < dist i j) :
    complementaryProjectionMatrix (commonSpace K O A) i j = 0 := by
  rw [complementaryProjectionMatrix_apply, Submodule.starProjection_orthogonal_val]
  have hsplit := commonSpace_eq_iSup_frozenComponents K dist F O A hO hsymm htri hrange
  rw [commonSpace_starProjection_single_eq_of_labels hsplit j]
  have hij : i ≠ j := by
    intro h
    subst j
    rw [hself] at hfar
    omega
  have hn : i ∉ O ∩ {x | frozenLabel dist F x = frozenLabel dist F j} := by
    rintro ⟨hi, hl⟩
    have hiF := hO hi
    have hjF : j ∈ F := by
      classical
      by_contra hj
      simp [frozenLabel, hiF, hj] at hl
    exact (not_le_of_gt hfar) (hdiam i hiF j hjF hl)
  have hz := commonSpace_apply_eq_zero
    ((commonSpace K (O ∩ {x | frozenLabel dist F x = frozenLabel dist F j}) A).starProjection_apply_mem
      (EuclideanSpace.single j 1)) hn
  simp [hz, EuclideanSpace.single, hij]

end QuantumPercolation.Finite
