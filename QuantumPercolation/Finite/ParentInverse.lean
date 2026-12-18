import QuantumPercolation.Finite.WindowMatrix
import QuantumPercolation.Finite.GapScales

/-! The deterministic parent inverse and strict gap once the tested
window has been placed in the enlarged common space. -/

namespace QuantumPercolation.Finite

open Matrix Module.End
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A confined half-open interval with endpoints beyond twice the
next-scale resolution gives the strict parent complementary gap and
the inverse throughout the parent test window. -/
theorem parent_gap_and_inverse_of_window (D : Matrix ι ι ℝ)
    (hD : D.toEuclideanLin.IsSymmetric) (U : Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : ∀ v ∈ U, D.toEuclideanLin v ∈ U)
    (hperp : ∀ v ∈ Uᗮ, D.toEuclideanLin v ∈ Uᗮ)
    {lo hi z : ℝ} (L : ℕ)
    (hlo : 2 * Real.exp (-Real.sqrt L) < z - lo)
    (hhi : 2 * Real.exp (-Real.sqrt L) < hi - z)
    (hs : spectralSubspace D.toEuclideanLin (Set.Ioc lo hi) ≤ U) :
    let T := D.toEuclideanLin.restrict hperp
    (∀ t : ℝ, HasEigenvalue T t → 2 * Real.exp (-Real.sqrt L) < |t - z|) ∧
    ∀ t ∈ testWindow L z, ∃ R : Matrix ι ι ℝ,
      IsProjectedInverse U (t • (1 : Matrix ι ι ℝ) - D) R ∧
      ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.exp (Real.sqrt L) ∧
      ∀ i j, |R i j| ≤ Real.exp (Real.sqrt L) := by
  dsimp only
  constructor
  · intro t ht
    obtain ⟨v, hv, hnv⟩ := ht.exists_hasEigenvector
    have heig : (v : EuclideanSpace ℝ ι) ∈ eigenspace D.toEuclideanLin t :=
      mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp hv))
    apply lt_abs_sub_of_not_mem_Ioc hlo hhi
    intro hmem
    have hvU := hs (eigenspace_le_spectralSubspace _ hmem heig)
    have hvzero : (v : EuclideanSpace ℝ ι) = 0 :=
      inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hvU v.property)
    exact hnv (Subtype.ext hvzero)
  · intro t ht
    let r := 2 * Real.exp (-Real.sqrt L)
    have hr : 0 < r := by dsimp [r]; positivity
    have hhalf : r / 2 = Real.exp (-Real.sqrt L) := by dsimp [r]; ring
    have hshift : |t - z| ≤ r / 2 := by
      rw [hhalf, abs_le]
      change z - Real.exp (-Real.sqrt L) ≤ t ∧ t ≤ z + Real.exp (-Real.sqrt L) at ht
      constructor <;> linarith [ht.1, ht.2]
    have hball : ∀ x, |x - z| < r → x ∈ Set.Ioc lo hi := by
      intro x hx
      rw [abs_lt] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨R, hR, hn, he⟩ := exists_projectedInverseMatrix_of_window D hD U hU hperp hs hr hshift hball
    have heq : (r / 2)⁻¹ = Real.exp (Real.sqrt L) := by
      rw [hhalf, ← Real.exp_neg, neg_neg]
    exact ⟨R, hR, heq ▸ hn, fun i j => heq ▸ he i j⟩

end QuantumPercolation.Finite
