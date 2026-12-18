import QuantumPercolation.Probability.MultiplierPolynomial

/-! The support and normalization used for measurability follow from Calculus itself. -/
namespace QuantumPercolation
open MeasureTheory Set ContinuousLinearMap
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι}

theorem Resolution.outside_null (S : Resolution T) (u : Waves ι) {r : ℝ} (hr : ‖T‖ < r) :
    S.mass u {t | r < |t|} = 0 := by
  letI := S.finite u
  let A := {t : ℝ | r < |t|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_id.abs
  let v := S.proj A hA u
  have hp := (norm_nonneg T).trans_lt hr
  let f := A.indicator (fun _ => (1:ℂ))
  let g := A.indicator (fun t : ℝ => (t:ℂ)⁻¹)
  have hb (t : ℝ) : ‖g t‖ ≤ r⁻¹ := by
    by_cases ht : t ∈ A
    · rw [show g t = (t:ℂ)⁻¹ from indicator_of_mem ht _,norm_inv,Complex.norm_real,Real.norm_eq_abs]
      exact inv_anti₀ hp (le_of_lt ht)
    rw [show g t = 0 from indicator_of_notMem ht _,norm_zero]
    positivity
  have hg : BorelBounded g := ⟨Measurable.indicator (by fun_prop) hA,r⁻¹,hb⟩
  have he (t : ℝ) : f t = g t * ((t:ℂ)-(0:ℝ)) := by
    by_cases ht : t ∈ A
    · have ht' : t ≠ 0 := abs_pos.mp (hp.trans ht)
      simp [f,g,ht,ht']
    simp [f,g,ht]
  have h := S.shift f g (bounded_indicator_const A hA 1) hg 0 he v
  have hv : S.proj A hA v = v := by
    unfold v
    rw [← comp_apply,S.proj_mul]
    simp
  have hf : S.apply f (bounded_indicator_const A hA 1) = S.proj A hA :=
    S.indicator_apply_eq_proj _ _
  rw [hf,hv,Complex.ofReal_zero,zero_smul,sub_zero] at h
  have hn : ‖v‖ = 0 := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_right hr (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne))
    have hh := ContinuousLinearMap.le_of_opNorm_le _ (S.norm_le g hg r⁻¹ hb) (T v)
    rw [← h,← div_eq_inv_mul,le_div_iff₀ hp,mul_comm] at hh
    exact hlt.not_ge (hh.trans (T.le_opNorm v))
  have hm := S.mass_proj u A hA
  change (S.mass u).real A = ‖v‖^2 at hm
  rw [hn,zero_pow (by decide : 2 ≠ 0)] at hm
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hm

theorem Calculus.support (X : Calculus) : SpectralSupport X := by
  constructor
  · intro ι _ T hT u
    let S := X.resolve T hT
    let Z : Waves ι →L[ℂ] Waves ι := 0
    have hZ : IsSelfAdjoint Z := by simp [Z, IsSelfAdjoint]
    let f := fun _ : ℝ => (1:ℂ)
    have hf : BorelBounded f := ⟨measurable_const,1,fun _ => le_of_eq norm_one⟩
    have he := X.intertwine hT hZ (ContinuousLinearMap.id ℂ (Waves ι)) 0 0 0
      (by intro v; simp [Z]) f hf hf u
    have hu := (X.resolve Z hZ).eigen f hf u 0 (by simp [Z])
    have hi : S.apply f hf u = u := by
      change (X.resolve Z hZ).apply f hf u = S.apply f hf u at he
      exact he.symm.trans (hu.trans (one_smul ℂ u))
    have h := S.apply_norm_sq f hf u
    rw [hi] at h
    letI := S.finite u
    simp [f] at h
    change S.mass u univ = _
    rw [h,ofReal_measureReal (measure_ne_top _ _)]
  · intro ι _ T hT u
    let S := X.resolve T hT
    let A (n : ℕ) := {t : ℝ | ‖T‖ + 1/((n:ℝ)+1) < |t|}
    have hz (n : ℕ) : S.mass u (A n) = 0 := S.outside_null u (by simp; positivity)
    refine measure_mono_null ?_ (measure_iUnion_null hz)
    intro t ht
    have h : ‖T‖ < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    exact mem_iUnion.mpr ⟨n,by unfold A; simp only [mem_setOf_eq]; linarith⟩

end QuantumPercolation
