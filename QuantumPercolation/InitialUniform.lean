import QuantumPercolation.InitialProbability

/-! Base case of Proposition 2.1, including all sizes from L to 100L. -/

namespace QuantumPercolation
open LatticeProb MeasureTheory Filter Set

theorem initial_uniform {d : ℕ} (hd : 0 < d) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ N : ℕ, L ≤ N → ∀ base : Site d, ∀ s ∈ Finset.Icc L (100*L),
      ∀ z ∈ squaredWindow d N,
      (shapeLaw d p).real
        {b | ¬boxTest (Finite.oddCellSet (cellBox base s)) b ∅ univ L z (initialRate d p)}
        ≤ scaleError d L := by
  have hν : 0 < stretch d := by unfold stretch; positivity
  have hβ : stretch d < beta := by
    have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [stretch,beta,div_lt_iff₀ (by positivity : 0 < (20:ℝ)*d)]
    linarith
  have hcost := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_initial_error_le (initialCost d) ((2*d+2 : ℕ) : ℝ) beta (stretch d) hν hβ)
  filter_upwards [hcost,initial_loss_small,eventually_gt_atTop 0] with L hC hl hL
  intro N hLN base s hsize z hz
  obtain ⟨hLs,hs⟩ := Finset.mem_Icc.mp hsize
  have hr : ((40000 : ℝ) * (L : ℝ)^2)⁻¹ ≤
      initialBottom d L N - (gammaTop d - ((s : ℝ)^2)⁻¹ / 2) := by
    unfold initialBottom
    linarith [initial_margin hL hLN hLs hs hl]
  have ht := sub_pos.mp (lt_of_lt_of_le (by positivity) hr)
  obtain ⟨hm,_,hlog⟩ := initialRate_bounds hd hp hp'
  rw [Real.rpow_natCast] at hC
  cases d with
  | zero => omega
  | succ d =>
    apply (initial_test_probability hp hp' hm.le hlog base (hL.trans_le hLs) hz ht).trans
    exact (mul_le_mul_of_nonneg_right (initial_cost_le (base := base) hd hs hL hr)
      (Real.exp_pos _).le).trans hC

end QuantumPercolation
