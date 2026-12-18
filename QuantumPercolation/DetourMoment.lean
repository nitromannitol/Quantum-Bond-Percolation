import QuantumPercolation.DetourCost

/-! The last excessive detour has an exponential moment uniform in the center. -/
namespace QuantumPercolation
open LatticeProb Filter MeasureTheory
variable {d : ℕ} {p : unitInterval} {A c C : ℝ}

def DetourMoment (p : unitInterval) (d : ℕ) (A c C : ℝ) : Prop :=
  ∀ x : Site d, Integrable (fun ω => Real.exp (c * detourMax A ω x)) (bondLaw d p) ∧
    (∫ ω, Real.exp (c * detourMax A ω x) ∂bondLaw d p) ≤ C

theorem ChemicalInput.comparison (h : ChemicalInput d p) :
    ∃ a c C : ℝ, 1 ≤ a ∧ 0 < c ∧ DetourMoment p d (a*d) c C ∧
      ∀ᵐ ω ∂bondLaw d p, PathComparison (a*d) ω := by
  obtain ⟨a,ca,ha,hca,K,hK⟩ := h.origin_bound
  let w (n : ℕ) := Real.exp (ca/2*n)
  have hs := summable_detourCost d K hca
  have hb := detour_cost_bound ha hca hK
  refine ⟨a,ca/2,w 0 + ∑' n, detourCost d K ca n,ha,half_pos hca,?_,?_⟩
  · intro x
    exact lastEvent_moment _ (measurable_detourShell (a*d) x) 0 w _
      (fun _ => (Real.exp_pos _).le) hs (hb x)
  have he : ∀ᵐ ω ∂bondLaw d p, ∀ x : Site d, ∀ᶠ n in atTop, ω ∉ detourShell (a*d) x n := by
    refine ae_all_iff.mpr fun x => ae_exclude_of_real_summable _ hs (Eventually.of_forall fun n => ?_)
    exact (le_mul_of_one_le_left measureReal_nonneg (Real.one_le_exp_iff.mpr
      (by positivity))).trans (hb x n)
  filter_upwards [he] with ω hω
  exact pathComparison_of_eventually (mul_nonneg (by linarith) (Nat.cast_nonneg d)) hω

theorem DetourMoment.tail (h : DetourMoment p d A c C) (hc : 0 < c)
    (x : Site d) (n : ℕ) :
    (bondLaw d p).real {ω | n < detourMax A ω x} ≤ C * Real.exp (-c * n) := by
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  have ht := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun ω => (Real.exp_pos _).le)) (h x).1 (Real.exp (c*n))
  refine le_trans ?_ (ht.trans (h x).2)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact measureReal_mono fun ω hn => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt hn)) hc.le)

end QuantumPercolation
