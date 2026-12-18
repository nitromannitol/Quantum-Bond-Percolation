import QuantumPercolation.ScaleRates
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Reaching every integer scale via admissible deterministic predecessors. -/

namespace QuantumPercolation
open Filter
noncomputable section

theorem eventually_step_ratio (α : ℕ) :
    ∀ᶠ h : ℕ in atTop, (h + 1)^α ≤ 2*h^α := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).const_add 1
  have hu := ht.pow α
  simp only [add_zero, one_pow] at hu
  filter_upwards [eventually_ge_atTop 1,hu.eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with h hh he
  have hp : 0 < (h:ℝ) := by positivity
  change (1 + (h:ℝ)⁻¹)^α < 2 at he
  rw [show 1 + (h:ℝ)⁻¹ = (h + 1) / h by field_simp,div_pow,div_lt_iff₀ (by positivity)] at he
  exact_mod_cast he.le

def ScaleChain (N α : ℕ) (L : ℕ → ℕ) : Prop :=
  0 < L 0 ∧ N ≤ (2 * L 0)^α ∧ L 0 ≤ N ∧
    ∀ n, L n ^ α ≤ L (n+1) ∧ L (n+1) ≤ 2 * L n ^ α

theorem chain_extend {N α : ℕ} {L : ℕ → ℕ} (hc : ScaleChain N α L)
    {j s : ℕ} (hl : L j ^ α ≤ s) (hu : s ≤ 2 * L j ^ α) :
    ∃ M : ℕ → ℕ, ScaleChain N α M ∧ M (j+1) = s := by
  let M := fun i => if i ≤ j then L i else s ^ (α ^ (i - (j+1)))
  have h0 : M 0 = L 0 := by simp [M]
  have hs : M (j+1) = s := by simp [M]
  refine ⟨M,⟨h0.symm ▸ hc.1,by rw [h0]; exact hc.2.1,by rw [h0]; exact hc.2.2.1,?_⟩,hs⟩
  intro i
  rcases lt_trichotomy i j with hij|rfl|hij
  · simpa only [M, if_pos hij.le, if_pos (show i+1 ≤ j by omega)] using hc.2.2.2 i
  · rw [hs,show M i = L i by simp [M]]
    exact ⟨hl,hu⟩
  · have he : M (i+1) = M i ^ α := by
      simp only [M,if_neg (by omega : ¬i+1 ≤ j),if_neg hij.not_ge,
        show i+1-(j+1) = i-(j+1)+1 by omega,pow_succ α, pow_mul]
    rw [he]
    omega

theorem scale_coverage {α : ℕ} (hα : 2 ≤ α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ≥ N, ∃ L, ScaleChain N α L ∧ ∃ j, L j = s := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (eventually_step_ratio α)
  have hn : α ≠ 0 := by omega
  filter_upwards [eventually_ge_atTop ((k+2)^α)] with N hN
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  suffices ∀ s : ℕ, N ≤ (2*s)^α → ∃ L, ScaleChain N α L ∧ ∃ j, L j = s by
    exact fun s hs => this s (hs.trans ((show s ≤ 2*s by omega).trans (Nat.le_self_pow hn _)))
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    by_cases h : s ≤ N
    · have hpos : 0 < s := by
        by_contra! hz
        simp [show s = 0 by omega,zero_pow hn] at hs
        omega
      refine ⟨fun i => s ^ (α ^ i),⟨by simpa using hpos,by simpa using hs,by simpa using h,?_⟩,0,by simp⟩
      intro i
      simp only [pow_succ α, pow_mul]
      omega
    let t := Nat.nthRoot α s
    have ht : k + 2 ≤ t := (Nat.le_nthRoot_iff hn).2 (hN.trans (by omega))
    have hl : t^α ≤ s := Nat.pow_nthRoot_le (Or.inl hn)
    have hu : s < (t+1)^α := Nat.lt_pow_nthRoot_add_one hn s
    have hts : t < s := calc
      t < t^2 := by nlinarith
      _ ≤ t^α := Nat.pow_le_pow_right (by omega) hα
      _ ≤ s := hl
    obtain ⟨L,hL,j,hj⟩ := ih t hts ((show N ≤ (t+1)^α by omega).trans
      (Nat.pow_le_pow_left (by omega) _))
    rw [← hj] at hl
    obtain ⟨M,hM,he⟩ := chain_extend hL hl (by rw [hj]; exact hu.le.trans (hk t (by omega)))
    exact ⟨M,hM,j+1,he⟩

end
end QuantumPercolation
