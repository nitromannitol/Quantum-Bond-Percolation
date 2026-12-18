import QuantumPercolation.ComponentCompact

/-! Closed-interval localization and the individual eigenvalue qualifications. -/
namespace QuantumPercolation
open LatticeProb Set Module.End Function
noncomputable section
variable {ι : Type} {d : ℕ} {T : Waves ι →L[ℂ] Waves ι}

theorem finite_support_compactModes {z : ℝ} {u : Waves ι} (hu : u ∈ compactModes T z) :
    (support ⇑u).Finite := by
  unfold compactModes at hu
  induction hu using Submodule.span_induction with
  | mem v hv => exact hv.1
  | zero => exact (Set.finite_empty.subset (fun i hi => (hi rfl).elim))
  | add v w _ _ hv hw =>
    apply (hv.union hw).subset
    intro i hi
    contrapose! hi
    simp only [mem_union,mem_support,not_or,not_not] at hi
    simp [hi]
  | smul c v _ hv =>
    apply hv.subset
    intro i hi
    contrapose! hi
    simp only [mem_support,not_not] at hi
    simp [hi]

theorem finite_support_decay (e : ι → Site d) {γ : ℝ} (hg : 0 < γ)
    {u : Waves ι} (hu : (support ⇑u).Finite) : LatticeDecay e γ u := by
  classical
  let r := hu.toFinset.sup (fun i => latticeDist (e i) 0)
  refine ⟨(‖u‖+1)*Real.exp (γ*r),by positivity,fun x => ?_⟩
  by_cases hx : u x = 0
  · rw [hx,norm_zero]
    positivity
  have hr : latticeDist (e x) 0 ≤ r := Finset.le_sup (f := fun i => latticeDist (e i) 0)
    (hu.mem_toFinset.mpr hx)
  rw [mul_assoc,← Real.exp_add]
  refine (lp.norm_apply_le_norm (by norm_num) u x).trans ?_
  have hh : (latticeDist (e x) 0:ℝ) ≤ r := by exact_mod_cast hr
  exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right
    (by positivity) (Real.one_le_exp_iff.mpr (by nlinarith)))

def edgeModes (T : Waves ι →L[ℂ] Waves ι) (t : ℝ) : Submodule ℂ (Waves ι) := by
  classical
  exact if IsAlgebraic ℚ t then compactModes T t else eigenspace T.toLinearMap (t:ℂ)

structure Localized (S : Resolution T) (e : ι → Site d) (ε γ : ℝ) : Prop where
  basis : ∃ B : Set (Waves ι), Orthonormal ℂ (fun x : B => x.val) ∧
    (∀ u ∈ B, LatticeDecay e γ u ∧ ∃ E ∈ Icc 0 ε, T u = (E:ℂ) • u ∧
      (IsAlgebraic ℚ E → (support ⇑u).Finite)) ∧
    (Submodule.span ℂ B).topologicalClosure =
      LinearMap.range (S.proj (Icc 0 ε) measurableSet_Icc).toLinearMap
  compact : ∀ E ∈ Icc 0 ε, IsAlgebraic ℚ E →
    (compactModes T E).topologicalClosure = eigenspace T.toLinearMap (E:ℂ)
  transcendental : ∀ E ∈ Icc 0 ε, Transcendental ℚ E →
    FiniteDimensional ℂ (eigenspace T.toLinearMap (E:ℂ)) ∧
      ∀ u ∈ eigenspace T.toLinearMap (E:ℂ), LatticeDecay e γ u

end
end QuantumPercolation
