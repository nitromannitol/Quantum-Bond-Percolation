import QuantumPercolation.Localization
import QuantumPercolation.Finite.SpectralBasis

/-! Orthogonal basis with finite support at each algebraic energy. -/
namespace QuantumPercolation
open LatticeProb Set Module.End Function
variable {ι : Type} [Countable ι] {d : ℕ} {T : Waves ι →L[ℂ] Waves ι}
  {ε γ : ℝ} {e : ι → Site d} {S : Resolution T}

theorem localized_of_envelope [DecidableEq ι] (he : Injective e) (hg : 0 < γ)
    (R : ι → ℝ)
    (h : ∀ x y, S.envelope (Icc 0 ε) x y ≤
      Real.exp (-γ * max ((latticeDist (e x) (e y):ℝ)-R x) 0))
    (hc : ∀ E ∈ Icc 0 ε, IsAlgebraic ℚ E →
      (compactModes T E).topologicalClosure = eigenspace T.toLinearMap (E:ℂ))
    (ht : ∀ E ∈ Icc 0 ε, Transcendental ℚ E →
      FiniteDimensional ℂ (eigenspace T.toLinearMap (E:ℂ)) ∧
        ∀ u ∈ eigenspace T.toLinearMap (E:ℂ), LatticeDecay e γ u) :
    Localized S e ε γ := by
  classical
  have hv (t : ℝ) (ht' : t ∈ Icc 0 ε) :
      (edgeModes T t).topologicalClosure = eigenspace T.toLinearMap (t:ℂ) := by
    by_cases ha : IsAlgebraic ℚ t
    · rw [edgeModes,if_pos ha,hc t ht' ha]
    rw [edgeModes,if_neg ha,← S.singleton_range]
    exact le_antisymm (Submodule.topologicalClosure_minimal _ le_rfl (S.range_proj_closed _ _))
      (Submodule.le_topologicalClosure _)
  obtain ⟨B,hB,hmem,hspan⟩ := Finite.exists_spectral_orthonormal_basis S.selfAdjoint _ _ hv
  refine ⟨⟨B,hB,?_,hspan.trans (spectral_span_of_envelope S e he isCompact_Icc hg R h).symm⟩,hc,ht⟩
  intro u hu
  obtain ⟨t,hti,htv⟩ := hmem u hu
  have heig : u ∈ eigenspace T.toLinearMap (t:ℂ) := hv t hti ▸
    (show u ∈ (edgeModes T t).topologicalClosure from Submodule.le_topologicalClosure _ htv)
  have hs (ha : IsAlgebraic ℚ t) : (support ⇑u).Finite := by
    rw [edgeModes,if_pos ha] at htv
    exact finite_support_compactModes htv
  refine ⟨?_,t,hti,mem_eigenspace_iff.mp heig,hs⟩
  by_cases ha : IsAlgebraic ℚ t
  · exact finite_support_decay e hg (hs ha)
  exact (ht t hti ha).2 u heig

theorem Localized.compact_basis (h : Localized S e ε γ)
    {t : ℝ} (ht : t ∈ Icc 0 ε) (ha : IsAlgebraic ℚ t) :
    ∃ B : Set (Waves ι), Orthonormal ℂ (fun x : B => x.val) ∧
      (∀ u ∈ B, (support ⇑u).Finite ∧ T u = (t:ℂ) • u) ∧
      (Submodule.span ℂ B).topologicalClosure = eigenspace T.toLinearMap (t:ℂ) := by
  letI := Finite.waves_separableSpace ι
  obtain ⟨B,hB,hs,hspan⟩ := Finite.exists_orthonormal_dense_subset (compactModes T t)
  exact ⟨B,hB,fun _ hu => ⟨finite_support_compactModes (hs hu),
    mem_eigenspace_iff.mp (compactModes_le T t (hs hu))⟩,hspan.trans (h.compact t ht ha)⟩

end QuantumPercolation
