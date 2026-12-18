import QuantumPercolation.SpectralColumns

/-! Completeness of the eigenvectors on a compact spectral window (§3.3). -/

namespace QuantumPercolation.Resolution
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)

theorem proj_zero_iff (s : Set ℝ) (hs : MeasurableSet s) (u : Waves ι) :
    S.proj s hs u = 0 ↔ S.mass u s = 0 := by
  letI := S.finite u
  rw [← measureReal_eq_zero_iff, S.mass_proj _ _ hs, sq_eq_zero_iff, norm_eq_zero]

theorem proj_inner (s : Set ℝ) (hs : MeasurableSet s) (u v : Waves ι) :
    ⟪u, S.proj s hs v⟫_ℂ = ⟪S.proj s hs u, v⟫_ℂ :=
  ((S.proj_adjoint s hs).isSymmetric u v).symm

theorem proj_proj (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : t ⊆ s) (u : Waves ι) : S.proj s hs (S.proj t ht u) = S.proj t ht u := by
  rw [← comp_apply, S.proj_mul]
  simp [inter_eq_right.mpr h]

theorem proj_eq_zero_of_orthogonal (s : Set ℝ) (hs : MeasurableSet s) (u : Waves ι)
    (h : ∀ v : Waves ι, ⟪S.proj s hs v, u⟫_ℂ = 0) : S.proj s hs u = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [S.proj_inner, S.proj_proj _ _ _ _ (Subset.rfl), h]

theorem range_proj_le_of_columns [DecidableEq ι] [Countable ι] {I : Set ℝ}
    (hI : IsCompact I) (hs : ∀ x, Summable fun y => S.envelope I y x)
    (V : Submodule ℂ (Waves ι))
    (hV : ∀ t ∈ I, Module.End.eigenspace T.toLinearMap (t : ℂ) ≤ V) :
    LinearMap.range (S.proj I hI.measurableSet).toLinearMap ≤ V.topologicalClosure := by
  classical
  let A := ⋃ x : ι, atoms (S.mass (delta x))
  have hA : A.Countable := countable_iUnion fun x => by
    letI := S.finite (delta x)
    exact countable_atoms _
  have hD := hI.measurableSet.diff hA.measurableSet
  have hd (x : ι) : S.proj (I \ A) hD (delta x) = 0 := by
    apply (S.proj_zero_iff _ _ _).mpr
    exact measure_mono_null (sdiff_subset_sdiff Subset.rfl (subset_iUnion _ x))
      (S.column_pure_point x hI (hs x))
  have hu (u : Waves ι) (hv : u ∈ Vᗮ) : S.proj I hI.measurableSet u = 0 := by
    have hz : S.proj (I \ A) hD u = 0 := by
      apply lp.ext
      funext x
      rw [← inner_delta, S.proj_inner, hd, inner_zero_left]
      rfl
    have ha : S.mass u (I ∩ A) = 0 := by
      rw [← biUnion_of_singleton (I ∩ A), measure_biUnion_null_iff (hA.mono inter_subset_right)]
      intro t ht
      apply (S.proj_zero_iff _ (measurableSet_singleton t) _).mp
      apply S.proj_eq_zero_of_orthogonal
      intro v
      apply Submodule.inner_right_of_mem_orthogonal _ hv
      apply hV t ht.1
      rw [← S.singleton_range]
      exact ⟨v,rfl⟩
    apply (S.proj_zero_iff _ _ _).mpr
    have hb := measure_union_null ((S.proj_zero_iff _ _ _).mp hz) ha
    exact measure_mono_null (by intro t ht; simp [ht]) hb
  rw [← V.orthogonal_orthogonal_eq_closure]
  rintro _ ⟨v,rfl⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hv
  change ⟪u, S.proj I hI.measurableSet v⟫_ℂ = 0
  rw [S.proj_inner, hu u hv, inner_zero_left]

theorem range_proj_closed (s : Set ℝ) (hs : MeasurableSet s) :
    IsClosed (LinearMap.range (S.proj s hs).toLinearMap : Set (Waves ι)) := by
  have he : (LinearMap.range (S.proj s hs).toLinearMap : Set (Waves ι)) =
      {u | S.proj s hs u = u} := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact S.proj_proj s s hs hs Subset.rfl v
    · intro h
      exact ⟨u,h⟩
  rw [he]
  exact isClosed_eq (S.proj s hs).continuous continuous_id

theorem spectral_span [DecidableEq ι] [Countable ι] {I : Set ℝ}
    (hI : IsCompact I) (hs : ∀ x, Summable fun y => S.envelope I y x) :
    LinearMap.range (S.proj I hI.measurableSet).toLinearMap =
      (⨆ t ∈ I, Module.End.eigenspace T.toLinearMap (t : ℂ)).topologicalClosure := by
  apply le_antisymm
  · exact S.range_proj_le_of_columns hI hs _ fun t ht => le_iSup₂_of_le t ht le_rfl
  · refine Submodule.topologicalClosure_minimal _ ?_ (S.range_proj_closed I hI.measurableSet)
    refine iSup₂_le fun t ht => ?_
    rw [← S.singleton_range]
    rintro _ ⟨v,rfl⟩
    exact ⟨_, S.proj_proj _ _ _ _ (singleton_subset_iff.mpr ht) v⟩

/-- The density step for compact modes at a single fixed energy in §3.3. -/
theorem eigenspace_le_closure_of_projected_delta [DecidableEq ι]
    (t : ℝ) (V : Submodule ℂ (Waves ι))
    (h : ∀ x : ι, S.proj {t} (measurableSet_singleton t) (delta x) ∈ V.topologicalClosure) :
    Module.End.eigenspace T.toLinearMap (t : ℂ) ≤ V.topologicalClosure := by
  rw [← S.singleton_range, ← Submodule.orthogonal_orthogonal_eq_closure]
  rintro _ ⟨v,rfl⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  change ⟪u, S.proj {t} (measurableSet_singleton t) v⟫_ℂ = 0
  have hz : S.proj {t} (measurableSet_singleton t) u = 0 := by
    apply lp.ext
    funext x
    rw [← inner_delta, S.proj_inner]
    have hx := h x
    rw [← Submodule.orthogonal_orthogonal_eq_closure] at hx
    exact Submodule.inner_left_of_mem_orthogonal hu hx
  rw [S.proj_inner, hz, inner_zero_left]

end QuantumPercolation.Resolution
