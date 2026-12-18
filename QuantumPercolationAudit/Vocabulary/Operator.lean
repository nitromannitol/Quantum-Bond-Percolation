import Mathlib
import QuantumPercolationAudit.Vocabulary.Parity

/- Copied verbatim from `QuantumPercolation/Operator.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb ContinuousLinearMap
open scoped ENNReal InnerProductSpace
noncomputable section

abbrev Waves (ι : Type) := lp (fun _ : ι => ℂ) 2

variable {ι κ : Type}

theorem pull_bound (e : ι ↪ κ) (b : ι → Bool) (u : Waves κ) (s : Finset ι) :
    ∑ x ∈ s, ‖if b x then u (e x) else 0‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖u‖ ^ (2 : ℝ≥0∞).toReal := by
  refine le_trans ?_ (lp.sum_rpow_le_norm_rpow (by norm_num) u (s.map e))
  rw [Finset.sum_map]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · norm_num

/-- Pull back along an injection, retaining only active coordinates. -/
def maskedPull (e : ι ↪ κ) (b : ι → Bool) : Waves κ →L[ℂ] Waves ι :=
  let f (u : Waves κ) (x : ι) := if b x then u (e x) else 0
  let L : Waves κ →ₗ[ℂ] Waves ι :=
    { toFun := fun u => ⟨f u, memℓp_gen' (pull_bound e b u)⟩
      map_add' := by
        intro u v
        apply lp.ext
        funext x
        change f (u + v) x = f u x + f v x
        simp [f, ite_add_ite]
      map_smul' := by
        intro c u
        apply lp.ext
        funext x
        change f (c • u) x = c • f u x
        simp [f, lp.coeFn_smul] }
  L.mkContinuous 1 (by
    intro u
    rw [one_mul]
    exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (pull_bound e b u))

variable {d : ℕ} (ω : Config d)

def forward (i : Fin d) : Waves (Site d) →L[ℂ] Waves (Site d) :=
  maskedPull (Equiv.addRight (unit i)).toEmbedding (fun x => ω (x,i))

def delta [DecidableEq ι] (x : ι) : Waves ι := lp.single 2 x 1

@[simp] theorem inner_delta [DecidableEq ι] (x : ι) (u : Waves ι) :
    ⟪delta x, u⟫_ℂ = u x := by
  simp [delta, lp.inner_single_left]

def adjacencyOp : Waves (Site d) →L[ℂ] Waves (Site d) :=
  ∑ i, (forward ω i + star (forward ω i))

theorem adjacencyOp_selfAdjoint : IsSelfAdjoint (adjacencyOp ω) := by
  simp [IsSelfAdjoint, adjacencyOp, star_sum, add_comm]

def H : Waves (Site d) →L[ℂ] Waves (Site d) :=
  (2 * (d : ℂ)) • (1 : Waves (Site d) →L[ℂ] Waves (Site d)) - adjacencyOp ω

theorem H_selfAdjoint : IsSelfAdjoint (H ω) := by
  apply IsSelfAdjoint.sub _ (adjacencyOp_selfAdjoint ω)
  simp [IsSelfAdjoint, star_smul]

end
end QuantumPercolation
