import QuantumPercolation.Finite.CubeNondecay
import QuantumPercolation.Finite.ChemicalLastExit
import QuantumPercolation.ComponentSpectral

/-! Transfer the disjoint-mode constructions to the actual component
Hilbert space, preserving multiplicity and nondecay. -/
namespace QuantumPercolation.Finite
open LatticeProb ContinuousLinearMap Module.End
open scoped InnerProductSpace Cardinal
noncomputable section
variable {d : ℕ}

/-- Restricting and extending a wave supported in S returns that wave. -/
theorem extend_restrict_supported (S : Set (Site d)) (u : Waves (Site d))
    (hu : ∀ x ∉ S, u x = 0) : adjoint (restrictTo S) (restrictTo S u) = u := by
  apply lp.ext
  funext x
  by_cases hx : x ∈ S
  · exact congrArg (fun v : Waves S => v ⟨x,hx⟩) (restrict_extend S (restrictTo S u))
  · rw [extend_outside S (restrictTo S u) hx, hu x hx]

theorem inner_restrict_supported (S : Set (Site d)) (u v : Waves (Site d))
    (hv : ∀ x ∉ S, v x = 0) :
    ⟪restrictTo S u, restrictTo S v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [← adjoint_inner_right, extend_restrict_supported S v hv]

/-- Infinite orthonormal families supported in one component retain their
orthonormality and infinite multiplicity after restriction. -/
theorem component_rank_of_supported_modes (ω : Config d) (a : Site d) {energy : ℝ}
    (u : ℕ → Waves (Site d)) (horth : Orthonormal ℂ u)
    (he : ∀ j, H ω (u j) = (energy:ℂ) • u j)
    (hsupp : ∀ j x, x ∉ cluster ω a → u j x = 0) :
    Cardinal.aleph0 ≤ Module.rank ℂ
      (eigenspace (compression ω (cluster ω a)).toLinearMap (energy:ℂ)) := by
  let f (j : ℕ) : eigenspace (compression ω (cluster ω a)).toLinearMap (energy:ℂ) :=
    ⟨restrictTo (cluster ω a) (u j), mem_eigenspace_iff.mpr (restrict_eigen ω a (he j))⟩
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪restrictTo (cluster ω a) (u i), restrictTo (cluster ω a) (u j)⟫_ℂ = _
    rw [inner_restrict_supported _ _ _ (hsupp j)]
    exact (orthonormal_iff_ite.mp horth) i j
  exact hf.linearIndependent.aleph0_le_rank

/-- A nonzero component-supported lattice eigenvector without lattice decay
restricts to a nonzero component eigenvector lacking both lattice and
chemical exponential decay. -/
theorem component_nondecay_of_supported_mode (ω : Config d) (a : Site d) {energy : ℝ}
    (u : Waves (Site d)) (he : H ω u = (energy:ℂ) • u) (hne : u ≠ 0)
    (hsupp : ∀ x ∉ cluster ω a, u x = 0)
    (hnd : ∀ γ : ℝ, 0 < γ → ¬ LatticeDecay (fun x : Site d => x) γ u) :
    ∃ v : Waves (cluster ω a),
      compression ω (cluster ω a) v = (energy:ℂ) • v ∧ v ≠ 0 ∧
      (∀ γ : ℝ, 0 < γ → ¬ LatticeDecay Subtype.val γ v) ∧
      (∀ γ : ℝ, 0 < γ → ¬ GraphDecay ω (cluster ω a) γ v) := by
  let S := cluster ω a
  let v := restrictTo S u
  refine ⟨v,restrict_eigen ω a he,?_,?_,?_⟩
  · intro hv
    apply hne
    rw [← extend_restrict_supported S u hsupp, ← show v = restrictTo S u from rfl, hv,map_zero]
  · intro γ hγ
    rintro ⟨C,hC,h⟩
    apply hnd γ hγ
    refine ⟨C,hC,fun x => ?_⟩
    by_cases hx : x ∈ S
    · exact h ⟨x,hx⟩
    · rw [hsupp x hx,norm_zero]
      positivity
  · intro γ hγ
    rintro ⟨c,C,hC,h⟩
    apply hnd γ hγ
    apply latticeDecay_of_center hγ c.val hC
    intro x
    by_cases hx : x ∈ S
    · have hc : c.val ∈ cluster ω x := by
        rw [cluster_eq_of_mem ω hx]
        exact c.property
      have hd := latticeDist_le_chemicalDist ω hc
      have hd' : (latticeDist x c.val:ℝ) ≤ chemicalDist ω x c.val := by exact_mod_cast hd
      have hv := h ⟨x,hx⟩
      change ‖u x‖ ≤ C * Real.exp (-γ*chemicalDist ω x c.val) at hv
      exact hv.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd' (neg_nonpos.mpr hγ.le))) hC.le)
    · rw [hsupp x hx,norm_zero]
      positivity

end
end QuantumPercolation.Finite
