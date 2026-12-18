import QuantumPercolation.LayerBudget
import QuantumPercolation.ActualContraction

/-! Parent volume and the absorption estimates, uniform in the translate. -/
namespace QuantumPercolation
open LatticeProb Filter Finite
variable {d : ℕ}

theorem eventually_parent_budget (hd : 0 < d) {mstar : ℝ} (hm : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ (c : Site d) (s : ℕ), 1 ≤ s → s ≤ 200*h^scalePower d →
      let M := Fintype.card (oddCellSet (cellBox c s))
      let A := localFactor h
      let δ := localError mstar h
      ∀ k : ℕ, k ≤ M →
      1 ≤ A ∧ 0 < δ ∧ δ ≤ 1/2 ∧ 2*δ*A*(1+2*A) ≤ 1/2 ∧
      (k:ℝ)*(Real.sqrt δ + 2*δ*A) < 1/(4*A) ∧
      12*A^2*Real.sqrt δ ≤ 1 ∧ 144*(M:ℝ)*A^4*δ < 1 := by
  filter_upwards [eventually_layer_budget (2^(d-1)*200^d) ((scalePower d * d : ℕ) : ℝ)
    (by positivity) hm] with h hb
  intro c s hs hu M A δ k hk
  have he : M = 2^(d-1) * s^d := by
    unfold M
    rw [Fintype.card_coe,card_oddCellSet,card_cellBox c s hd]
  have hlo : 1 ≤ M := by rw [he]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hu' : M ≤ 2^(d-1)*200^d*h^(scalePower d*d) := by
    rw [he,pow_mul,mul_assoc,← mul_pow]
    gcongr
  have ha : 1 ≤ A := Real.one_le_exp_iff.mpr (by positivity)
  have hδ : 0 < δ := Real.exp_pos _
  have hd' : δ ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_mul,neg_div]
    exact neg_nonpos.mpr (by positivity))
  refine ⟨ha,hδ,layer_budget ha hδ.le hd' (by exact_mod_cast hlo : 1 ≤ (M:ℝ))
    (by exact_mod_cast hk : (k:ℝ) ≤ M) ?_⟩
  rw [Real.rpow_natCast] at hb
  refine lt_of_le_of_lt ?_ hb
  gcongr
  exact_mod_cast hu'

end QuantumPercolation
