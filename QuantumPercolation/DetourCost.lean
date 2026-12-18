import QuantumPercolation.ChemicalShell
import QuantumPercolation.LastMoment

/-! Uniform summability even after an exponential weight. -/
namespace QuantumPercolation
open LatticeProb Filter MeasureTheory
noncomputable section
variable {d K : ℕ} {p : unitInterval} {a c : ℝ}

def detourCost (d K : ℕ) (c : ℝ) (n : ℕ) :=
  if K ≤ n then (((2*n+1)^d:ℕ):ℝ) * Real.exp (-(c/2)*n) else Real.exp (c/2*n)

theorem summable_detourCost (d K : ℕ) (hc : 0 < c) : Summable (detourCost d K c) := by
  refine ((Real.summable_pow_mul_exp_neg_nat_mul d (half_pos hc)).mul_left
    (((3^d : ℕ) : ℝ))).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with n hn hn'
  rw [detourCost,if_pos hn,Real.norm_of_nonneg (by positivity),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact_mod_cast (show (2*n+1)^d ≤ 3^d*n^d by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _)

theorem detour_cost_bound (ha : 1 ≤ a) (hc : 0 < c)
    (h : ∀ y : Site d, K ≤ latticeOne y →
      (bondLaw d p).real (detour 0 y (a*latticeOne y)) ≤ Real.exp (-c*latticeOne y))
    (x : Site d) (n : ℕ) :
    Real.exp (c/2*n) * (bondLaw d p).real (detourShell (a*d) x n) ≤ detourCost d K c n := by
  unfold detourCost
  split
  next hn =>
    refine (mul_le_mul_of_nonneg_left (detourShell_bound ha hc h x hn) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm,← Real.exp_add,show c/2*n + -c*n = -(c/2)*n by ring]
  next =>
    exact mul_le_of_le_one_right (Real.exp_pos _).le ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

def detourMax (A : ℝ) (ω : Config d) (x : Site d) :=
  lastEvent (detourShell A x) 0 ω

theorem measurable_detourMax (A : ℝ) (x : Site d) :
    Measurable (fun ω => detourMax A ω x) :=
  measurable_lastEvent _ _ (measurable_detourShell A x)

def detourAllowance (A : ℝ) (ω : Config d) (x : Site d) :=
  let M := detourMax A ω x
  A * ((M:ℝ)+1) + ((2*M+1)^d : ℕ)

def PathComparison (A : ℝ) (ω : Config d) : Prop :=
  ∀ x : Site d, ∀ y ∈ cluster ω x, (chemicalDist ω x y:ℝ) ≤
    A * latticeDist x y + detourAllowance A ω x

theorem pathComparison_of_eventually {A : ℝ} (hA : 0 ≤ A) {ω : Config d}
    (h : ∀ x, ∀ᶠ n in atTop, ω ∉ detourShell A x n) : PathComparison A ω := by
  intro x y hy
  apply Finite.chemicalDist_le_last_exit ω x hA (detourMax A ω x) _ hy
  intro z hz hdist
  by_contra! hbad
  apply beyond_lastEvent _ 0 (h x) hdist
  refine Set.mem_iUnion₂.mpr ⟨z,?_,hz,hbad⟩
  exact Finset.mem_filter.mpr ⟨(Finite.mem_largeCubeFinset_iff_latticeDist _ _ _).mpr
    (latticeDist_comm z x).le,rfl⟩

end
end QuantumPercolation
