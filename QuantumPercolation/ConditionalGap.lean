import QuantumPercolation.RadialCount

/-! Lemma 6.1 before averaging, with the actual record and all exceptional activations fixed. -/
namespace QuantumPercolation
open Filter LatticeProb Finite
variable {d : ℕ} {p : unitInterval}

theorem FiniteLaw.prob_two {α : Type} [Fintype α] (P : FiniteLaw α)
    {A B E : α → Prop} {r : ℝ} (ha : P.prob A ≤ r) (hb : P.prob B ≤ r)
    (he : ∀ x, E x → A x ∨ B x) : P.prob E ≤ 2*r := by
  classical
  rw [two_mul]
  apply le_trans _ (add_le_add ha hb)
  unfold FiniteLaw.prob FiniteLaw.expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.mass_nonneg x)
  by_cases h : E x
  · rcases he x h with h'|h' <;> simp [h,h'] <;> split <;> norm_num
  simp [h]
  split_ifs <;> norm_num

theorem eventually_conditional_gap (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    {mstar : ℝ} (hmstar : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ), L n = h →
      h ^ scalePower d ≤ L (n+1) → L (n+1) ≤ 2 * h ^ scalePower d →
      2 ≤ z → mstar ≤ m (n+1) → m n ≤ 1 → m (n+1) = m n - rateLoss h →
      (∀ j, 1 ≤ L j) → (∀ j, 2*L j ≤ L (j+1)) →
      (∀ (b : CellIndex d → Star d) a i, diameterBound (activationFrozenStage L m z b a i) (L i)) →
      ∀ s ∈ Finset.Icc (L (n+1)) (100*L (n+1)), ∀ c : Site d,
      ∀ w : CellSample d, w ∉ notReady L m z n s c →
        let q := starActivation d p
        let C := cellBox c s
        let P := FiniteLaw.product (fun _ : oddCellSet C => FiniteLaw.bernoulli q q.2.1 q.2.2)
        P.prob (fun v => redrawSample L m z n C w v ∈
          stageFailed L m z (n+1) s c ∪ gapFailed L m z (n+1) s c) ≤
            2 * Real.exp (-(3*((h^(d+1):ℕ):ℝ)^15)) := by
  filter_upwards [eventually_gap_cover hd hmstar,eventually_redraw_bound hd hp hp' hmstar]
    with h hcover hb
  intro L m z n hn hl hu hz hmin hmax hstep hpos hscale hdiam s hs c w hw q C P
  obtain ⟨lo,hi,ho,hi',hlo,hhi,hc⟩ := hcover L m z n hn hl hu (by linarith)
    hmin hmax hstep hdiam
  subst h
  have hm : mstar ≤ m n := hmin.trans (hstep.trans_le (sub_le_self _ (rateLoss_nonneg _)))
  have ht := hb L m z n rfl hu hz hm hmax hpos hscale (fun b a => hdiam b a n) s hs c
  refine P.prob_two (ht lo hlo ho w) (ht hi hhi hi' w) ?_
  intro v hv
  refine (hc s hs c hv).resolve_left ?_
  have he := (refreshed_records L m z n C w
    (Function.extend (columnCell C) v (fun _ => false))).2
  change badCells L m z n (redrawSample L m z n C w v) = badCells L m z n w at he
  change ¬ ((L n ^ (d+1))^16 : ℕ) <
    (badCells L m z n (redrawSample L m z n C w v) ∩ parentPlusBox c s (L (n+1))).encard
  rw [he]
  exact hw

end QuantumPercolation
