import QuantumPercolation.Finite.CubeSlowMode
import QuantumPercolation.SpectralSplit
import QuantumPercolation.SpectralComplete

/-! Exponentially bounded columns are summable on the lattice and every subset. -/
namespace QuantumPercolation
open Filter Set LatticeProb Finite
variable {d : ℕ}

theorem summable_lattice_exp (x : Site d) {c : ℝ} (hc : 0 < c) :
    Summable fun y => Real.exp (-c * latticeDist x y) := by
  let S (n : ℕ) := {y | latticeDist x y = n}
  have hs (n : ℕ) : S n ⊆ (largeCubeFinset x n : Set (Site d)) := by
    intro y hy
    exact (mem_largeCubeFinset_iff_latticeDist x n y).mpr
      ((latticeDist_comm y x).trans (show latticeDist x y = n from hy)).le
  letI (n : ℕ) : Fintype (S n) := ((largeCubeFinset x n).finite_toSet.subset (hs n)).fintype
  have hp (y : Site d) : ∃! n, y ∈ S n := ⟨_,rfl,fun _ h => Eq.symm h⟩
  apply (summable_partition (fun _ => (Real.exp_pos _).le) hp).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  refine ((Real.summable_pow_mul_exp_neg_nat_mul d hc).mul_left
    (((3^d : ℕ) : ℝ))).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcard : Fintype.card (S n) ≤ 3^d * n^d := by
    let e : S n → largeCubeFinset x n := fun y => ⟨y.val,hs n y.property⟩
    refine (Fintype.card_le_of_injective e (fun _ _ he => Subtype.ext (congrArg (fun z : largeCubeFinset x n => z.val) he))).trans ?_
    rw [Fintype.card_coe,card_largeCubeFinset,← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have he (y : S n) : latticeDist x y.val = n := y.property
  rw [tsum_fintype]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le

theorem spectral_span_of_envelope {ι : Type} [Countable ι] [DecidableEq ι]
    {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T) (e : ι → Site d)
    (he : Function.Injective e) {I : Set ℝ} (hI : IsCompact I) {γ : ℝ} (hg : 0 < γ)
    (R : ι → ℝ)
    (h : ∀ x y, S.envelope I x y ≤ Real.exp (-γ * max ((latticeDist (e x) (e y):ℝ)-R x) 0)) :
    LinearMap.range (S.proj I hI.measurableSet).toLinearMap =
      (⨆ t ∈ I, Module.End.eigenspace T.toLinearMap (t:ℂ)).topologicalClosure := by
  apply S.spectral_span hI
  intro x
  refine (((summable_lattice_exp (e x) hg).comp_injective he).mul_left
    (Real.exp (γ * R x))).of_nonneg_of_le ?_ ?_
  · intro y
    exact (norm_nonneg _).trans (S.entry_le_envelope (f := fun _ => 0)
      (I := I) ⟨measurable_const,by simp⟩ y x)
  intro y
  rw [S.envelope_symm]
  apply (h x y).trans
  simp only [Function.comp_apply,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [le_max_left ((latticeDist (e x) (e y):ℝ)-R x) 0]

end QuantumPercolation
