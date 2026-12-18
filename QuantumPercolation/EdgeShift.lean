import QuantumPercolation.OddBlock
import QuantumPercolation.SpectralBoundary
import QuantumPercolation.SpectralSplit

/-! Shifting a multiplier supported at the lower edge away from the diagonal energy. -/
namespace QuantumPercolation
open Set MeasureTheory LatticeProb ContinuousLinearMap
variable {d : ℕ}

theorem Resolution.scalar {ι : Type} {T : Waves ι →L[ℂ] Waves ι}
    (S : Resolution T) (c : ℂ) (f : ℝ → ℂ) (hf : BorelBounded f)
    (hg : BorelBounded (fun t => c * f t)) :
    S.apply _ hg = c • S.apply f hf := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro u
  apply (starRingEnd ℂ).injective
  simp only [ContinuousLinearMap.coe_coe, inner_conj_symm,
    _root_.smul_apply, inner_smul_right, S.integral,integral_const_mul]

theorem edge_shift {a : ℝ} (ha : a < 2*d) (ω : Config d) (S : Resolution (H ω))
    {f : ℝ → ℂ} (hf : Admissible (Icc 0 a) f) :
    ∃ g : ℝ → ℂ, ∃ hg : Admissible (Icc 0 a) g, ∀ u,
      ((2*d-a:ℝ):ℂ) • S.apply f hf.bounded u = S.apply g hg.bounded (adjacencyOp ω u) := by
  let c := 2*(d:ℝ)-a
  have hc : 0 < c := sub_pos.mpr ha
  let g := fun t : ℝ => (c:ℂ) * f t / ((2*d-t:ℝ):ℂ)
  have hg : Admissible (Icc 0 a) g := by
    refine ⟨by unfold g; have := hf.1; fun_prop,fun t => ?_,fun t ht => by simp [g,hf.2.2 _ ht]⟩
    by_cases ht : t ∈ Icc 0 a
    · have h : c ≤ 2*d-t := sub_le_sub_left ht.2 _
      unfold g
      rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hc,abs_of_pos (hc.trans_le h),
        div_le_iff₀ (hc.trans_le h),one_mul]
      exact (mul_le_of_le_one_right hc.le (hf.2.1 t)).trans h
    simp [g,hf.2.2 _ ht]
  have hb : BorelBounded (fun t => (-(c:ℂ)) * f t) :=
    ⟨measurable_const.mul hf.1,‖-(c:ℂ)‖,fun t => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hf.2.1 t)⟩
  have he (t : ℝ) : (-(c:ℂ)) * f t = g t * ((t:ℂ) - ((2*d:ℝ):ℂ)) := by
    by_cases ht : t ∈ Icc 0 a
    · have hn : ((2*d-t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr
        (ht.2.trans_lt ha).ne')
      rw [show (t:ℂ) - ((2*d:ℝ):ℂ) = -((2*d-t:ℝ):ℂ) by push_cast; ring,
        mul_neg]
      unfold g
      rw [div_mul_cancel₀ _ hn,neg_mul]
    simp [g,hf.2.2 _ ht]
  refine ⟨g,hg,fun u => ?_⟩
  have hh := S.shift _ g hb hg.bounded (2*d) he u
  rw [S.scalar _ f hf.bounded, _root_.smul_apply,neg_smul,
    show H ω u - ((2*d:ℝ):ℂ) • u = -adjacencyOp ω u by simp [H],
    map_neg,neg_inj] at hh
  exact hh

end QuantumPercolation
