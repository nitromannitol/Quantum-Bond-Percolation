import QuantumPercolation.LevelOrthogonal

/-! The projected inverse gives the full rational column at a distant coordinate,
including at invisible eigenvalues. -/
namespace QuantumPercolation
open Matrix Finite
open scoped InnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M R : Matrix ι ι ℝ} {x j : ι} {s : Finset ℝ} {v : ℝ → EuclideanSpace ℝ ι}
  {U : Submodule ℝ (EuclideanSpace ℝ ι)} {z : ℝ}

theorem projected_level_entry
    (hr : IsProjectedInverse U (z • (1 : Matrix ι ι ℝ) - M) R)
    {w : EuclideanSpace ℝ ι} {t : ℝ} (he : M.toEuclideanLin w = t • w)
    (hj : (U.starProjection w) j = 0) :
    (z = t → w j = 0) ∧ (R.toEuclideanLin w) j = w j / (z-t) := by
  have he' : (z • (1 : Matrix ι ι ℝ) - M).toEuclideanLin w = (z-t) • w := by
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,he,sub_smul]
    simp
  have hp := hr.1 w
  rw [he',map_smul,Submodule.starProjection_orthogonal_val] at hp
  have hcoord : (z-t) * (R.toEuclideanLin w) j = w j := by
    simpa [hj] using congrArg (fun u : EuclideanSpace ℝ ι => u j) hp
  by_cases h : z = t
  · subst t
    rw [sub_self,zero_smul,eq_comm,sub_eq_zero] at hp
    have hw : w ∈ U := hp.symm ▸ U.starProjection_apply_mem w
    simp [hr.2.2 w hw,show w j = 0 by simpa using hcoord.symm]
  exact ⟨fun he => (h he).elim,(eq_div_iff (sub_ne_zero.mpr h)).mpr
    ((mul_comm _ _).trans hcoord)⟩

theorem projected_sum_entry
    (hr : IsProjectedInverse U (z • (1 : Matrix ι ι ℝ) - M) R)
    (he : ∀ t, M.toEuclideanLin (v t) = t • v t)
    (hs : ∑ t ∈ s, v t = EuclideanSpace.single x 1)
    (hj : ∀ t ∈ s, (U.starProjection (v t)) j = 0) :
    (z ∈ s → v z j = 0) ∧ (∑ t ∈ s, v t j / (z-t)) = R j x := by
  refine ⟨fun hz => (projected_level_entry hr (he z) (hj z hz)).1 rfl,?_⟩
  calc
    _ = ∑ t ∈ s, (R.toEuclideanLin (v t)) j := Finset.sum_congr rfl fun t ht =>
      (projected_level_entry hr (he t) (hj t ht)).2.symm
    _ = (R.toEuclideanLin (∑ t ∈ s, v t)) j := by simp
    _ = R j x := by rw [hs]; simp [Matrix.toLpLin_apply,EuclideanSpace.single]

end QuantumPercolation
