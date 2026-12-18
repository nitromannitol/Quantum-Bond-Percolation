import QuantumPercolation.BoxRecord

/-! Reindex all spectral levels of a column by the odd-site equivalence. -/
namespace QuantumPercolation
open Matrix Finite
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}

def moveLevel (h : M.IsHermitian) (e : ι ≃ κ) (x : ι) (t : ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j => levelVector h (EuclideanSpace.single x 1) t (e.symm j)

omit [Fintype κ] in
theorem moveLevel_sum (h : M.IsHermitian) (e : ι ≃ κ) (x : ι) :
    ∑ t ∈ levels h, moveLevel h e x t = EuclideanSpace.single (e x) 1 := by
  apply PiLp.ext
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  have hh := congrArg (fun u : EuclideanSpace ℝ ι => u i)
    (sum_levelVector h (EuclideanSpace.single x 1))
  by_cases hi : i = x <;> simpa [moveLevel,hi] using hh

theorem moveLevel_eigen (h : M.IsHermitian) (e : ι ≃ κ)
    (he : M = D.submatrix e e) (x : ι) (t : ℝ) :
    D.toEuclideanLin (moveLevel h e x t) = t • moveLevel h e x t := by
  apply PiLp.ext
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  have hh := congrFun (levelVector_eigen h (EuclideanSpace.single x 1) t) i
  change (D *ᵥ ⇑(moveLevel h e x t)) (e i) = t * moveLevel h e x t (e i)
  subst M
  rw [mulVec,dotProduct,← e.sum_comp]
  simpa [mulVec,dotProduct,moveLevel] using hh

end
end QuantumPercolation
