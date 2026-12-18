import QuantumPercolation.Finite.CommonCalculus

/-! The common projection's finite spectral columns are component-local
also for arbitrary complex multipliers. -/
namespace QuantumPercolation.Finite
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ}

/-- Every distinct finite spectral level of the common-space column vanishes
outside the occupied sites of the source's frozen component. -/
theorem star_levelVector_commonColumn_eq_zero (Q : Finset (OddSite d))
    (b : StarPatterns d) (F O A : Set Q) (hOF : O ⊆ F)
    {a : Q → ℝ} (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hM : (oddSquare (starIncidence Q b) a).IsHermitian) {i j : Q}
    (hi : i ∉ O ∩ {x | frozenLabel (fun u v : Q => oddDistance u.val v.val) F x =
      frozenLabel (fun u v : Q => oddDistance u.val v.val) F j})
    {t : ℝ} (ht : t ∈ levels hM) :
    levelVector hM ((commonSpace (gram (starIncidence Q b)) O A).starProjection
      (EuclideanSpace.single j 1)) t i = 0 := by
  classical
  let v := (commonSpace (gram (starIncidence Q b)) O A).starProjection
    (EuclideanSpace.single j 1)
  let f := fun s : ℝ => if s = t then (1:ℝ) else 0
  have h := star_finiteSpectralFunction_commonColumn_eq_zero Q b F O A hOF hO hA hM f hi
  change (finiteSpectralFunction (oddSquare (starIncidence Q b) a) hM f v) i = 0 at h
  rw [finiteSpectralFunction_eq_levels] at h
  have he : (∑ s ∈ levels hM, f s • levelVector hM v s) = levelVector hM v t := by
    rw [Finset.sum_eq_single_of_mem t ht]
    · simp [f]
    · intro s _ hs
      simp [f,hs]
  rwa [he] at h

/-- The full finite complex functional-calculus column on the common
projection has the same component locality, for any complex multiplier. -/
theorem star_complexFunction_commonColumn_eq_zero (Q : Finset (OddSite d))
    (b : StarPatterns d) (F O A : Set Q) (hOF : O ⊆ F)
    {a : Q → ℝ} (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hM : (oddSquare (starIncidence Q b) a).IsHermitian) (f : ℝ → ℂ) {i j : Q}
    (hi : i ∉ O ∩ {x | frozenLabel (fun u v : Q => oddDistance u.val v.val) F x =
      frozenLabel (fun u v : Q => oddDistance u.val v.val) F j}) :
    ∑ t ∈ levels hM, f t * (levelVector hM ((commonSpace (gram (starIncidence Q b)) O A).starProjection
      (EuclideanSpace.single j 1)) t i : ℂ) = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  rw [star_levelVector_commonColumn_eq_zero Q b F O A hOF hO hA hM hi ht,
    Complex.ofReal_zero,mul_zero]

end
end QuantumPercolation.Finite
