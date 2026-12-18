import QuantumPercolation.ScaleTest
import QuantumPercolation.Finite.InitialPowers
import QuantumPercolation.Finite.InitialResolvent
import QuantumPercolation.Probability.BernoulliLattice

/-! Simultaneous initial resolvent test for all completions and test energies. -/

namespace QuantumPercolation
open Set MeasureTheory LatticeProb
noncomputable section

def shapeLaw (d : ℕ) (p : unitInterval) :=
  Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p)

def initialBottom (d L N : ℕ) := gammaTop d - ((N : ℝ)^5)⁻¹ - Real.exp (-Real.sqrt L)

theorem initial_test_probability {d : ℕ} {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) {m : ℝ} (hm : 0 ≤ m)
    (hlog : 4*m ≤ -Real.log ((p : ℝ) / (starActivation (d+1) p : ℝ)))
    (base : Site (d+1)) {s L N : ℕ} (hs : 0 < s)
    {z : ℝ} (hz : z ∈ squaredWindow (d+1) N)
    (ht : gammaTop (d+1) - ((s : ℝ)^2)⁻¹ / 2 < initialBottom (d+1) L N) :
    let Q := Finite.oddCellSet (cellBox base s)
    (shapeLaw (d+1) p).real {b | ¬boxTest Q b ∅ univ L z m} ≤
      (Q.card : ℝ)^2 * (initialBottom (d+1) L N - (gammaTop (d+1) - ((s : ℝ)^2)⁻¹ / 2))⁻¹ *
        Real.exp (-((L : ℝ)^beta)) := by
  let Q := Finite.oddCellSet (cellBox base s)
  letI := starShapeLaw_isProbabilityMeasure (Nat.succ_pos d) hp
  letI : IsProbabilityMeasure (shapeLaw (d+1) p) := by unfold shapeLaw; infer_instance
  have hgap : 0 ≤ ((s : ℝ)^2)⁻¹ := by positivity
  have hbase : 0 ≤ gammaTop (d+1) - ((s : ℝ)^2)⁻¹ := by
    have h₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h₂ : ((s : ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
    unfold gammaTop
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hn (b : Finite.StarPatterns (d+1)) (n : ℕ) (i j : Q) :
      (Finite.gram (Finite.starIncidence Q b) ^ n) i j ≤
        (gammaTop (d+1) - ((s : ℝ)^2)⁻¹)^n := by
    cases n with
    | zero => simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
    | succ n => exact Finite.starGram_pow_entry_le_cellBox base hs b (Nat.succ_pos n) i j
  refine le_trans (measureReal_mono ?_) (prob_initialStarSeries_le (Nat.succ_pos d)
    hp hp' Q (cutoff := (L : ℝ)^beta) hgap hm hlog hbase ht hn)
  intro b hb
  by_contra h
  apply hb
  intro a ha _ _ t ht'
  have ht₀ : gammaTop (d+1) - ((s : ℝ)^2)⁻¹ < initialBottom (d+1) L N := by linarith
  have ht₁ : initialBottom (d+1) L N ≤ t :=
    (sub_le_sub hz.1 le_rfl).trans ht'.1
  obtain ⟨hu,he⟩ := Finite.initial_cellBox_inv_entry_le base hs b a (fun i => (ha i).2) ht₀ ht₁
  refine ⟨_,?_,fun i j => (he i j).trans (le_of_not_ge fun hle => h ⟨i,j,hle⟩)⟩
  rw [commonSpace_empty]
  exact projected_inverse_empty _ hu

end
end QuantumPercolation
