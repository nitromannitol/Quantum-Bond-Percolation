import QuantumPercolation.RestrictedSpan

/-! The component parity conjugation and its spectral projection form. -/
namespace QuantumPercolation
open LatticeProb Set ContinuousLinearMap
noncomputable section
variable {d : ℕ}

def componentParity (s : Set (Site d)) : Waves s →L[ℂ] Waves s :=
  (restrictTo s).comp ((parityUnitary d).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (adjoint (restrictTo s)))

theorem componentParity_restrict (s : Set (Site d)) (u : Waves (Site d)) :
    componentParity s (restrictTo s u) = restrictTo s (parityUnitary d u) := by
  apply lp.ext
  funext x
  change paritySign x.val * (restrictTo s (adjoint (restrictTo s) (restrictTo s u))) x =
    paritySign x.val * (restrictTo s u) x
  rw [restrict_extend]

theorem componentParity_involutive (s : Set (Site d)) : Function.Involutive (componentParity s) := by
  intro v
  let u := adjoint (restrictTo s) v
  have h : restrictTo s u = v := restrict_extend s v
  have hj : parityUnitary d (parityUnitary d u) = u := lp.ext (parity_parity u)
  rw [← h,componentParity_restrict,componentParity_restrict,hj]

theorem componentParity_norm (s : Set (Site d)) (v : Waves s) (x : s) :
    ‖componentParity s v x‖ = ‖v x‖ := by
  rw [← restrict_extend s v,componentParity_restrict]
  exact norm_parity _ x.val

variable (ω : Config d) (a : Site d)

theorem componentParity_compression (v : Waves (cluster ω a)) :
    let J := componentParity (cluster ω a)
    let T := compression ω (cluster ω a)
    J (T (J v)) = (4*(d:ℂ)) • v - T v := by
  let s := cluster ω a
  have he (u) : compression ω s (restrictTo s u) = restrictTo s (H ω u) := by
    rw [← comp_apply,← component_intertwine,comp_apply]
  dsimp only
  rw [← restrict_extend s v,componentParity_restrict,he,componentParity_restrict,
    parityUnitary_H,map_sub,map_smul,he]

theorem component_upper_projection (X : Calculus) (ε : ℝ) (v : Waves (cluster ω a)) :
    let J := componentParity (cluster ω a)
    let S := componentResolution ω a X
    S.proj (Icc (4*d-ε) (4*d)) measurableSet_Icc (J v) =
      J (S.proj (Icc 0 ε) measurableSet_Icc v) := by
  let u := adjoint (restrictTo (cluster ω a)) v
  have hr : restrictTo (cluster ω a) u = v := restrict_extend _ _
  let f := (Icc (4*(d:ℝ)-ε) (4*d)).indicator (fun _ => (1:ℂ))
  let g := (Icc 0 ε).indicator (fun _ => (1:ℂ))
  have hg : (fun t : ℝ => f (4*d-t)) = g := by
    funext t
    have hh : 4*(d:ℝ)-t ∈ Icc (4*d-ε) (4*d) ↔ t ∈ Icc 0 ε := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Icc 0 ε
    · exact (indicator_of_mem (hh.mpr ht) _).trans (indicator_of_mem ht (fun _ => (1:ℂ))).symm
    exact (indicator_of_notMem (mt hh.mp ht) _).trans (indicator_of_notMem ht _).symm
  have hb : BorelBounded g := bounded_indicator_const _ measurableSet_Icc _
  have he := spectral_reflect X ω f (bounded_indicator_const _ measurableSet_Icc _)
    (hg.symm ▸ hb) u
  simp only [hg] at he
  dsimp only
  rw [← hr,componentParity_restrict,component_projection,component_projection,
    componentParity_restrict,← Resolution.indicator_apply_eq_proj,
    ← Resolution.indicator_apply_eq_proj]
  exact congrArg (restrictTo (cluster ω a)) he

end
end QuantumPercolation
