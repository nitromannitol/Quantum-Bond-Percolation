import QuantumPercolation.Statements
import QuantumPercolation.CellBoxes

/-! Zero extension and the odd block of the squared adjacency operator. -/

namespace QuantumPercolation
open LatticeProb ContinuousLinearMap
noncomputable section
variable {ι κ : Type} (e : ι ↪ κ)

def collectSites : Waves κ →L[ℂ] Waves ι := maskedPull e (fun _ => true)
def extendSites : Waves ι →L[ℂ] Waves κ := adjoint (collectSites e)

theorem norm_extendSites : ‖extendSites e‖ ≤ 1 := by
  rw [extendSites, LinearIsometryEquiv.norm_map]
  exact norm_maskedPull_le _ _

@[simp] theorem collectSites_apply (u : Waves κ) (x : ι) :
    collectSites e u x = u (e x) := rfl

theorem collectSites_delta [DecidableEq ι] [DecidableEq κ] (x : ι) :
    collectSites e (delta (e x)) = delta x := by
  apply lp.ext
  funext y
  simp [delta, Pi.single_apply, e.injective.eq_iff]

@[simp] theorem extendSites_apply (v : Waves ι) (x : ι) :
    extendSites e v (e x) = v x := by
  classical
  rw [extendSites, ← inner_delta, adjoint_inner_right, collectSites_delta, inner_delta]

theorem extendSites_zero (v : Waves ι) {x : κ} (hx : x ∉ Set.range e) :
    extendSites e v x = 0 := by
  classical
  have h : collectSites e (delta x) = 0 := by
    apply lp.ext
    funext y
    have hy : e y ≠ x := fun eq => hx ⟨y,eq⟩
    simp [delta, hy]
  rw [extendSites, ← inner_delta, adjoint_inner_right, h, inner_zero_left]

theorem extendSites_delta [DecidableEq ι] [DecidableEq κ] (x : ι) :
    extendSites e (delta x) = delta (e x) := by
  apply lp.ext
  funext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨z,rfl⟩ := hy
    rw [extendSites_apply, ← collectSites_apply e, collectSites_delta]
  · have h : y ≠ e x := fun eq => hy ⟨x,eq.symm⟩
    rw [extendSites_zero _ _ hy]
    simp [delta,h]

variable {d : ℕ} (ω : Config d)

def oddEmbedding (d : ℕ) : CellIndex d ↪ Site d :=
  (cellEquiv d).toEmbedding.trans (Function.Embedding.subtype IsOddSite)

def oddToLattice : Waves (CellIndex d) →L[ℂ] Waves (Site d) :=
  (adjacencyOp ω).comp (extendSites (oddEmbedding d))

def cellOperator : Waves (CellIndex d) →L[ℂ] Waves (CellIndex d) :=
  (adjoint (oddToLattice ω)).comp (oddToLattice ω)

theorem cellOperator_positive : (cellOperator ω).IsPositive :=
  isPositive_adjoint_comp_self _

theorem cellOperator_selfAdjoint : IsSelfAdjoint (cellOperator ω) :=
  (cellOperator_positive ω).isSelfAdjoint

theorem norm_cellOperator_le : ‖cellOperator ω‖ ≤ gammaTop d := by
  have h : ‖oddToLattice ω‖ ≤ 2 * (d : ℝ) := by
    apply (opNorm_comp_le _ _).trans
    exact (mul_le_mul (norm_adjacencyOp_le ω) (norm_extendSites _) (norm_nonneg _)
      (by positivity)).trans (le_of_eq (mul_one _))
  rw [cellOperator, norm_adjoint_comp_self, gammaTop, sq]
  exact mul_self_le_mul_self (norm_nonneg _) h

theorem cellOperator_apply (v : Waves (CellIndex d)) (x : CellIndex d) :
    cellOperator ω v x = adjacency ω (adjacency ω (extendSites (oddEmbedding d) v))
      (siteOfCell x).val := by
  have h : adjoint (adjacencyOp ω) = adjacencyOp ω := adjacencyOp_selfAdjoint ω
  rw [cellOperator, oddToLattice, adjoint_comp, h, extendSites, adjoint_adjoint,
    comp_apply, comp_apply, comp_apply, collectSites_apply, adjacencyOp_apply]
  have ha (u : Waves (Site d)) : ⇑(adjacencyOp ω u) = adjacency ω u :=
    funext (adjacencyOp_apply ω u)
  rw [ha]
  rfl

end
end QuantumPercolation
