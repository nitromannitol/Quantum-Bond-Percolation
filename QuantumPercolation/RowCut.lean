import QuantumPercolation.CutMatrix
import QuantumPercolation.RowWeight

/-! Bound the response at the center and its immediate neighbors. -/

namespace QuantumPercolation
open Matrix
variable {ι : Type} [Fintype ι] {K R : Matrix ι ι ℝ} {a w f φ : ι → ℝ}
  {d : ι → ι → ℕ} {S : Set ι} {x : ι} {Γ b m r H Z C : ℝ}

theorem cut_response (hΓ : 0 ≤ Γ) (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i, ∑ j, K i j ≤ Γ)
    (hm : 0 ≤ m) (hr : r ≤ m) (hr₀ : 0 ≤ r) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (hd : ∀ i j k, d i k ≤ d i j + d j k) (hn : ∀ i j, K i j ≠ 0 → d i j ≤ 1)
    (hp : ∀ i, φ x - φ i ≤ d x i) (hR : ∀ i j, |R i j| ≤ Real.exp (b - m*d i j))
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i ∈ S, Real.exp (r*φ x) * |f i| ≤ C)
    (hw : ∀ i ∈ S, ∀ j ∉ S, K i j ≠ 0 →
      H ≤ d x j ∧ Real.exp (r*φ j) * |w j| ≤ Z)
    {i : ι} (hi : d x i ≤ 1) :
    Real.exp (r*φ x) * |(R *ᵥ ((Real.sqrt ∘ a) * cutSource K S f w)) i| ≤
      Fintype.card ι * (Real.exp b * C + Γ * (Real.exp (b + 2*m - (m-r)*H) * Z)) := by
  rw [Matrix.mulVec,dotProduct]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,Pi.mul_apply,abs_mul,Function.comp_apply,abs_of_nonneg (Real.sqrt_nonneg _),
    ← mul_assoc]
  have hle := mul_le_of_le_one_left (abs_nonneg (cutSource K S f w j))
    (Real.sqrt_le_one.mpr (ha j).2)
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.exp (r*φ x) * |R i j|)).trans ?_
  by_cases hj : j ∈ S
  · rw [cutSource,Set.indicator_of_mem hj,Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity :
      0 ≤ Real.exp (r*φ x) * |R i j|)).trans ?_
    rw [mul_add]
    apply add_le_add
    · rw [mul_comm (Real.exp _),mul_assoc]
      have hR' : |R i j| ≤ Real.exp b := (hR i j).trans
        (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
      exact mul_le_mul hR' (hf j hj) (by positivity) (Real.exp_pos _).le
    · apply scaled_row (by positivity) (by positivity) (hk j) (hs j)
      intro k hne
      by_cases hks : k ∈ S
      · rw [Set.indicator_of_notMem (by simpa using hks : k ∉ Sᶜ),abs_zero,mul_zero]
        positivity
      rw [Set.indicator_of_mem (Set.mem_compl hks)]
      obtain ⟨he,hw'⟩ := hw j hj k hks hne
      have ht : (d x k : ℝ) ≤ (d i j : ℝ) + 2 := by
        exact_mod_cast (show d x k ≤ d i j + 2 by
          have := hd x i k
          have := hd i j k
          have := hn j k hne
          omega)
      exact boundary_weight_apply hm hr hr₀ he ht (hp k) (hR i j) hw'
  · rw [cutSource,Set.indicator_of_notMem hj,abs_zero,mul_zero]
    positivity

end QuantumPercolation
