import QuantumPercolation.Parity

/-! Realization of (1.1) on complex ℓ². -/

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

theorem norm_maskedPull_le (e : ι ↪ κ) (b : ι → Bool) : ‖maskedPull e b‖ ≤ 1 :=
  by
    apply opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (pull_bound e b u)

variable {d : ℕ} (ω : Config d)

def forward (i : Fin d) : Waves (Site d) →L[ℂ] Waves (Site d) :=
  maskedPull (Equiv.addRight (unit i)).toEmbedding (fun x => ω (x,i))

theorem forward_apply (i : Fin d) (u : Waves (Site d)) (x : Site d) :
    forward ω i u x = if ω (x,i) then u (x + unit i) else 0 := rfl

def delta [DecidableEq ι] (x : ι) : Waves ι := lp.single 2 x 1

@[simp] theorem inner_delta [DecidableEq ι] (x : ι) (u : Waves ι) :
    ⟪delta x, u⟫_ℂ = u x := by
  simp [delta, lp.inner_single_left]

theorem forward_delta (i : Fin d) (x : Site d) :
    forward ω i (delta x) =
      if ω (x - unit i,i) then delta (x - unit i) else 0 := by
  apply lp.ext
  funext y
  rw [forward_apply]
  by_cases h : y = x - unit i
  · subst y
    split <;> simp_all [delta]
  · have h' : y + unit i ≠ x := mt (fun e => eq_sub_iff_add_eq.mpr e) h
    split_ifs <;> simp [delta, h, h']

theorem backward_apply (i : Fin d) (u : Waves (Site d)) (x : Site d) :
    adjoint (forward ω i) u x = if ω (x - unit i,i) then u (x - unit i) else 0 := by
  rw [← inner_delta, adjoint_inner_right, forward_delta]
  split <;> simp

def adjacencyOp : Waves (Site d) →L[ℂ] Waves (Site d) :=
  ∑ i, (forward ω i + star (forward ω i))

theorem adjacencyOp_apply (u : Waves (Site d)) (x : Site d) :
    adjacencyOp ω u x = adjacency ω u x := by
  rw [← inner_delta, adjacencyOp, _root_.sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_apply, inner_add_right, inner_delta, inner_delta, star_eq_adjoint,
    forward_apply, backward_apply]

theorem norm_adjacencyOp_le : ‖adjacencyOp ω‖ ≤ 2 * (d : ℝ) := by
  unfold adjacencyOp
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (1 + 1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_add_le _ _).trans
      rw [star_eq_adjoint, LinearIsometryEquiv.norm_map]
      exact add_le_add (norm_maskedPull_le _ _) (norm_maskedPull_le _ _)
    _ = _ := by simp; ring

theorem adjacencyOp_selfAdjoint : IsSelfAdjoint (adjacencyOp ω) := by
  simp [IsSelfAdjoint, adjacencyOp, star_sum, add_comm]

def H : Waves (Site d) →L[ℂ] Waves (Site d) :=
  (2 * (d : ℂ)) • (1 : Waves (Site d) →L[ℂ] Waves (Site d)) - adjacencyOp ω

theorem H_apply (u : Waves (Site d)) (x : Site d) :
    H ω u x = hamiltonian ω u x := by
  simp [H, hamiltonian, lp.coeFn_smul, adjacencyOp_apply]

theorem H_selfAdjoint : IsSelfAdjoint (H ω) := by
  apply IsSelfAdjoint.sub _ (adjacencyOp_selfAdjoint ω)
  simp [IsSelfAdjoint, star_smul]

theorem H_positive : (H ω).IsPositive := by
  refine ⟨(H_selfAdjoint ω).isSymmetric, fun u => ?_⟩
  change 0 ≤ (⟪H ω u, u⟫_ℂ).re
  change 0 ≤ (⟪(2 * (d : ℂ)) • u - adjacencyOp ω u, u⟫_ℂ).re
  rw [inner_sub_left, inner_smul_left,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.sub_re, sub_nonneg, map_mul, map_ofNat, map_natCast]
  have hm := (adjacencyOp ω).le_of_opNorm_le (norm_adjacencyOp_le ω) u
  calc
    _ ≤ ‖⟪adjacencyOp ω u, u⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖adjacencyOp ω u‖ * ‖u‖ := norm_inner_le_norm _ _
    _ ≤ 2 * d * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    _ = _ := by simp [mul_assoc, pow_two]

theorem norm_H_le : ‖H ω‖ ≤ 4 * (d : ℝ) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  have hi := norm_id_le (𝕜 := ℂ) (E := Waves (Site d))
  change ‖(1 : Waves (Site d) →L[ℂ] Waves (Site d))‖ ≤ 1 at hi
  nlinarith [norm_adjacencyOp_le ω]

def parityUnitary (d : ℕ) : Waves (Site d) ≃ₗᵢ[ℂ] Waves (Site d) :=
  let P (u : Waves (Site d)) : Waves (Site d) :=
    ⟨parity u, memℓp_gen (by
      simp only [norm_parity]
      exact (lp.memℓp u).summable (by norm_num))⟩
  have inv (u : Waves (Site d)) : P (P u) = u := lp.ext (parity_parity u)
  { toFun := P
    invFun := P
    left_inv := inv
    right_inv := inv
    map_add' := fun u v => lp.ext (funext fun x => mul_add (paritySign x) (u x) (v x))
    map_smul' := fun c u => lp.ext (funext fun x => mul_left_comm (paritySign x) c (u x))
    norm_map' := fun u => le_antisymm
      (lp.norm_mono (by norm_num) (fun x => (norm_parity u x).le))
      (lp.norm_mono (by norm_num) (fun x => (norm_parity u x).ge)) }

theorem parityUnitary_H (u : Waves (Site d)) :
    parityUnitary d (H ω (parityUnitary d u)) = (4 * (d : ℂ)) • u - H ω u := by
  apply lp.ext
  funext x
  change paritySign x * H ω (parityUnitary d u) x = 4 * (d : ℂ) * u x - H ω u x
  rw [H_apply, H_apply]
  exact parity_conjugation ω u x

end
end QuantumPercolation
