import QuantumPercolation.Finite.CommonBlocks
import QuantumPercolation.Finite.CellIncidence
import QuantumPercolation.Statements

/-! Projected resolvent test in §2.3, with the inverse extended by zero
on the discarded subspace. -/

namespace QuantumPercolation
open Matrix Set
open scoped InnerProductSpace
noncomputable section

def scalePower (d : ℕ) := 300 * d * (d+1)
def beta : ℝ := 9/10
def testWindow (s : ℕ) (z : ℝ) :=
  Icc (z - Real.exp (-Real.sqrt s)) (z + Real.exp (-Real.sqrt s))
def scaleError (d s : ℕ) := Real.exp (-((s : ℝ)^stretch d))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def IsProjectedInverse (U : Submodule ℝ (EuclideanSpace ℝ ι))
    (M R : Matrix ι ι ℝ) : Prop :=
  (∀ v, R.toEuclideanLin (M.toEuclideanLin v) = Uᗮ.starProjection v) ∧
  (∀ v, M.toEuclideanLin (R.toEuclideanLin v) = Uᗮ.starProjection v) ∧
  (∀ v ∈ U, R.toEuclideanLin v = 0)

theorem projected_inverse_empty (M : Matrix ι ι ℝ) (hu : IsUnit M) :
    IsProjectedInverse ⊥ M M⁻¹ := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨fun v => ?_,fun v => ?_,?_⟩
  · simp [Matrix.toLpLin_apply, Submodule.starProjection_top, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h]
  · simp [Matrix.toLpLin_apply, Submodule.starProjection_top, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h]
  · simp

theorem commonSpace_empty (K : Matrix ι ι ℝ) (A : Set ι) :
    Finite.commonSpace K ∅ A = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  exact PiLp.ext fun i => Finite.commonSpace_apply_eq_zero hv (notMem_empty i)

variable {d : ℕ}

def oddDistance (i j : OddSite d) := cellDist ((cellEquiv d).symm i) ((cellEquiv d).symm j)

def boxTest (Q : Finset (OddSite d)) (b : Finite.StarPatterns d)
    (O A : Set Q) (s : ℕ) (z m : ℝ) : Prop :=
  let B := Finite.starIncidence Q b
  let U := Finite.commonSpace (Finite.gram B) O A
  ∀ a : Q → ℝ, (∀ i, a i ∈ Icc (0 : ℝ) 1) →
    (∀ i ∈ O, a i = 1) → (∀ i ∉ O, i ∉ A → a i = 0) →
    ∀ t ∈ testWindow s z, ∃ R : Matrix Q Q ℝ,
      IsProjectedInverse U (t • (1 : Matrix Q Q ℝ) - Finite.oddSquare B a) R ∧
      ∀ i j : Q, |R i j| ≤ Real.exp ((s : ℝ)^beta - m * oddDistance i.val j.val)

end
end QuantumPercolation
