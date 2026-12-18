import QuantumPercolation.CellMatrix

/-! Group the real orthonormal expansion by distinct eigenvalues before
taking boundary traces. -/

namespace QuantumPercolation
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)

def levels : Finset ℝ := Finset.univ.image hM.eigenvalues

theorem card_levels : (levels hM).card ≤ Fintype.card ι := Finset.card_image_le

def levelVector (u : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  ∑ i ∈ Finset.univ.filter (fun i => hM.eigenvalues i = t),
    (hM.eigenvectorBasis.repr u i) • hM.eigenvectorBasis i

theorem sum_levelVector (u : EuclideanSpace ℝ ι) :
    ∑ t ∈ levels hM, levelVector hM u t = u := by
  unfold levelVector levels
  rw [Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem hM.eigenvalues)]
  exact hM.eigenvectorBasis.sum_repr u

theorem levelVector_eigen (u : EuclideanSpace ℝ ι) (t : ℝ) :
    M *ᵥ ⇑(levelVector hM u t) = t • ⇑(levelVector hM u t) := by
  suffices h : M.toEuclideanLin (levelVector hM u t) = t • levelVector hM u t by
    exact congrArg (fun x : EuclideanSpace ℝ ι => ⇑x) h
  rw [levelVector, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : M.toEuclideanLin (hM.eigenvectorBasis i) = t • hM.eigenvectorBasis i := by
    apply PiLp.ext
    intro j
    exact congrFun ((hM.mulVec_eigenvectorBasis i).trans
      (by rw [(Finset.mem_filter.mp hi).2]; rfl)) j
  rw [map_smul, he, smul_comm]

variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d)) (x : Q)

def boxLevel (t : ℝ) : Waves Q :=
  asWave (levelVector (boxMatrix_symmetric ω Q) (EuclideanSpace.single x 1) t)

theorem boxLevel_eigen (t : ℝ) :
    boxOperator ω Q (boxLevel ω Q x t) = (t : ℂ) • boxLevel ω Q x t := by
  apply lp.ext
  funext j
  change boxOperator ω Q (boxLevel ω Q x t) j = (t : ℂ) * boxLevel ω Q x t j
  rw [boxLevel, boxMatrix_action, levelVector_eigen, Pi.smul_apply, asWave_apply,
    smul_eq_mul, Complex.ofReal_mul]

theorem sum_boxLevel :
    ∑ t ∈ levels (boxMatrix_symmetric ω Q), boxLevel ω Q x t = delta x := by
  simp only [boxLevel, ← map_sum, sum_levelVector]
  apply lp.ext
  funext j
  rw [asWave_apply]
  by_cases hj : j = x <;> simp [delta, hj]

end
end QuantumPercolation
