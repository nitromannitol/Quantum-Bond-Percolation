import QuantumPercolation.BoxRate

/-! Density of finitely supported solutions from eventual exclusion of a
fixed energy from each center's bad sets. -/

namespace QuantumPercolation
open Set Filter Function
open scoped Topology
noncomputable section

variable {ι : Type} (T : Waves ι →L[ℂ] Waves ι) (z : ℝ)

def compactModes : Submodule ℂ (Waves ι) :=
  Submodule.span ℂ {u | (support ⇑u).Finite ∧ T u = (z : ℂ) • u}

theorem compactModes_le : compactModes T z ≤ Module.End.eigenspace T.toLinearMap (z : ℂ) := by
  apply Submodule.span_le.mpr
  intro u hu
  exact Module.End.mem_eigenspace_iff.mpr hu.2

variable {d : ℕ} {m a b : ℝ} (ω : Config d)

theorem compact_density (S : Resolution (cellOperator ω)) (hd : 0 < d) (hm : 0 < m)
    (hz : z ∈ Icc a b) (hgood : ∀ x, ∀ᶠ s in atTop, z ∉ badBox ω x a b m s) :
    (compactModes (cellOperator ω) z).topologicalClosure =
      Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ) := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ (compactModes_le _ _)
    rw [← S.singleton_range]
    exact S.range_proj_closed _ _
  apply S.eigenspace_le_closure_of_projected_delta
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have ht : Tendsto (fun s : ℕ => Real.exp (-(m/8) * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -(m/8) < 0))
  obtain ⟨s,hs,hx,hr,he⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    ((hgood x).and ((surface_eventually d hm).and (ht.eventually (gt_mem_nhds hε))))).exists
  have hp : 0 < s := by omega
  rw [badBox, dif_pos hp] at hx
  let y : centerBox x s := ⟨x,center_mem x hp⟩
  obtain ⟨hfin,heig,herr⟩ := singleton_approximation ω (centerBox x s) y S
    (Real.exp_pos _).le (a := a) (b := b) (z := z) ⟨hz,hx⟩
  refine ⟨_,Submodule.subset_span (show _ ∈ {u : Waves (CellIndex d) |
    (support ⇑u).Finite ∧ cellOperator ω u = (z : ℂ) • u} from ⟨hfin,heig⟩),?_⟩
  rw [dist_eq_norm]
  exact ((herr.trans (centered_surface hd x hs m)).trans
    ((le_add_of_nonneg_right (surface_nonneg d s m)).trans hr)).trans_lt he

end
end QuantumPercolation
