import QuantumPercolation.StageCover

/-! Induction with the readiness cost and both fixed-level count errors. -/

namespace QuantumPercolation
open LatticeProb Finite Filter MeasureTheory
variable {d : ℕ} {p : unitInterval}

theorem eventually_stage_bound (hd : 2 ≤ d) (hp : 0 < (p:ℝ))
    {mstar : ℝ} (hmstar : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ), L n = h →
      h ^ scalePower d ≤ L (n+1) → L (n+1) ≤ 2 * h ^ scalePower d →
      1 ≤ z → mstar ≤ m (n+1) → m n ≤ 1 → m (n+1) = m n - rateLoss h →
      (∀ j, 1 ≤ L j) → (∀ j, 2*L j ≤ L (j+1)) →
      (∀ (b : CellIndex d → Star d) a i, diameterBound (activationFrozenStage L m z b a i) (L i)) →
      StageBound d p L m z n →
      (∀ s ∈ Finset.Icc (L (n+1)) (100*L (n+1)), ∀ c : Site d, ∀ t ∈ testWindow h z,
        Transcendental ℚ t → (cellActivationLaw d p).real (countFailure L m z n s c t) ≤
          Real.exp (-(3*((h^(d+1):ℕ):ℝ)^15))) →
      StageBound d p L m z (n+1) := by
  have hd' : 0 < d := by omega
  letI := starShapeLaw_isProbabilityMeasure hd' hp
  letI : IsProbabilityMeasure (cellActivationLaw d p) := by unfold cellActivationLaw; infer_instance
  filter_upwards [eventually_stage_cover hd hmstar,eventually_readiness_base_le d hd',
    eventually_ge_atTop (2^(d-1)*6001^d),eventually_ge_atTop 4] with h hcover hbase hlarge hh
  intro L m z n hn hl hu hz hmin hmax hstep hpos hscale hdiam hprev hcount s hs c
  obtain ⟨lo,hi,ho,hi',hlo,hhi,hc⟩ := hcover L m z n hn hl hu hz hmin hmax hstep hdiam
  subst h
  rw [scalePower_eq_rho] at hu
  have ht := readiness_stretch_bound hd' _ _ hu
  have hnready : (cellActivationLaw d p).real (notReady L m z n s c) ≤
      scaleError d (L (n+1))/2 :=
    prob_activation_nonready_le p hd' hp L m z n hpos hscale hlarge
      (parentPlusBox c s (L (n+1))) hprev ht (hbase _ hu c s (Finset.mem_Icc.mp hs).2)
  have hr : 4 ≤ L n ^ (d+1) := hh.trans (Nat.le_self_pow (by omega) _)
  have hsum := two_gap_levels_failure_le_half hr (s := (L (n+1):ℝ)^stretch d)
    (by simpa only [Nat.cast_pow] using ht)
  refine (measureReal_mono (hc s hs c)).trans ((measureReal_union_le _ _).trans
    ((add_le_add hnready ((measureReal_union_le _ _).trans
      (add_le_add (hcount s hs c lo hlo ho) (hcount s hs c hi hhi hi')))).trans ?_))
  unfold scaleError
  linarith

end QuantumPercolation
