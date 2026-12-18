import QuantumPercolation.CellLocality

/-! Boundary residual identity for zero-extended finite eigenvectors in §3.2. -/

namespace QuantumPercolation
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d))

def boxInclusion : Q ↪ CellIndex d := Function.Embedding.subtype (· ∈ Q)

def boxOperator : Waves Q →L[ℂ] Waves Q :=
  (collectSites (boxInclusion Q)).comp ((cellOperator ω).comp (extendSites (boxInclusion Q)))

theorem boxOperator_selfAdjoint : IsSelfAdjoint (boxOperator ω Q) := by
  have h : adjoint (cellOperator ω) = cellOperator ω := cellOperator_selfAdjoint ω
  rw [IsSelfAdjoint, boxOperator, star_eq_adjoint, extendSites, adjoint_comp, adjoint_comp,
    adjoint_adjoint, h]
  rfl

def exterior : Waves (CellIndex d) →L[ℂ] Waves (CellIndex d) :=
  maskedPull (Function.Embedding.refl _) (fun x => decide (x ∉ Q))

theorem exterior_apply (u : Waves (CellIndex d)) (x : CellIndex d) :
    exterior Q u x = if x ∉ Q then u x else 0 := by
  change (if decide (x ∉ Q) then u x else 0) = _
  simp

def exteriorColumn (j : CellIndex d) := exterior Q (cellOperator ω (delta j))

theorem norm_exteriorColumn_le (j : CellIndex d) :
    ‖exteriorColumn ω Q j‖ ≤ gammaTop d := by
  apply (le_of_opNorm_le (exterior Q) (norm_maskedPull_le _ _) _).trans
  rw [one_mul]
  apply (le_of_opNorm_le _ (norm_cellOperator_le ω) _).trans
  simp [delta,lp.norm_single]

theorem boxExtension_zero (p : Waves Q) {x : CellIndex d} (hx : x ∉ Q) :
    extendSites (boxInclusion Q) p x = 0 := by
  apply extendSites_zero
  rintro ⟨y,rfl⟩
  exact hx y.property

theorem exterior_eq_boundary_sum (u : Waves (CellIndex d))
    (hu : ∀ x ∉ Q, u x = 0) :
    exterior Q (cellOperator ω u) =
      ∑ j : innerBoundary Q, u j.val • exteriorColumn ω Q j.val := by
  let v := ∑ j : innerBoundary Q, u j.val • delta j.val
  have he (y : CellIndex d) : v y = if y ∈ innerBoundary Q then u y else 0 := by
    rw [← inner_delta]
    unfold v
    rw [inner_sum]
    simp only [inner_smul_right, inner_delta]
    simp only [delta, lp.coeFn_single, Pi.single_apply]
    by_cases h : y ∈ innerBoundary Q
    · rw [if_pos h, Finset.sum_eq_single (⟨y,h⟩ : innerBoundary Q)]
      · simp
      · intro j _ hj
        simp [show y ≠ j.val from fun e => hj (Subtype.ext e.symm)]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro j _
      simp [show y ≠ j.val from fun e => h (e.symm ▸ j.property)]
  have hv : exterior Q (cellOperator ω v) =
      ∑ j : innerBoundary Q, u j.val • exteriorColumn ω Q j.val := by
    simp only [v, map_sum, map_smul, exteriorColumn]
  rw [← hv]
  apply lp.ext
  funext x
  rw [exterior_apply, exterior_apply]
  split
  · rename_i hx
    apply cellOperator_congr_near
    intro y hy
    rw [he]
    split
    · rfl
    · rename_i hn
      apply hu
      intro hym
      apply hn
      refine (mem_innerBoundary _ _).mpr ⟨hym,x,hx,?_⟩
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hym)
      rw [cellDist_comm]
      exact le_antisymm hy (le_trans (by simp [hxy]) (le_max_right _ _))
  · rfl

theorem box_eigen_residual (p : Waves Q) (t : ℂ) (hp : boxOperator ω Q p = t • p) :
    cellOperator ω (extendSites (boxInclusion Q) p) - t • extendSites (boxInclusion Q) p =
      ∑ j : innerBoundary Q, extendSites (boxInclusion Q) p j.val • exteriorColumn ω Q j.val := by
  rw [← exterior_eq_boundary_sum ω Q _ (fun _ h => boxExtension_zero Q p h)]
  apply lp.ext
  funext x
  rw [exterior_apply]
  change _ - t • extendSites (boxInclusion Q) p x = _
  split
  · rename_i hx
    rw [boxExtension_zero Q p hx, smul_zero, sub_zero]
  · rename_i hx
    let y : Q := ⟨x,not_not.mp hx⟩
    apply sub_eq_zero.mpr
    change boxOperator ω Q p y = t • extendSites (boxInclusion Q) p (boxInclusion Q y)
    rw [hp, extendSites_apply]
    rfl

end
end QuantumPercolation
