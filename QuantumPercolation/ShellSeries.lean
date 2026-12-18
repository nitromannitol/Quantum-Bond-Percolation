import QuantumPercolation.BadShell
import QuantumPercolation.CompactAlmostSure
import QuantumPercolation.LastMoment

/-! Summable majorants for the exceptional shell probabilities. -/

namespace QuantumPercolation
open Filter MeasureTheory Set
noncomputable section

def shellConstant (d : ℕ) := (2^(d-1) * 3^d) * (2 * (2 * 2^(d-1) + 1))

theorem shellCost_le (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    shellCost d s ≤ shellConstant d * s^(2*d) := by
  have hp : 1 ≤ s^d := one_le_pow₀ hs
  have h₁ : (2*s+1)^d ≤ (3*s)^d := Nat.pow_le_pow_left (by omega) _
  have h₂ : 2 * (2^(d-1) * s^d) + 1 ≤ (2 * 2^(d-1) + 1) * s^d := by
    rw [add_mul, one_mul,mul_assoc]
    exact Nat.add_le_add_left hp _
  unfold shellCost shellConstant
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)).trans ?_
  rw [mul_pow,two_mul d,pow_add]
  exact le_of_eq (by ring)

variable {d : ℕ}

theorem summable_shell_cost (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    Summable fun s : ℕ => (shellCost d s : ℝ) * Real.exp (-c * (s : ℝ)^stretch d) := by
  refine ((summable_stretched (2*d) (stretch_pos hd) hc).mul_left
    (shellConstant d : ℝ)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact_mod_cast shellCost_le d hs

def shellEvent (x : CellIndex d) (a b m : ℝ) (L s : ℕ) : Set (Config d) :=
  if L ≤ s then badShell x a b m s else ∅

def cellRadius (x : CellIndex d) (a b m : ℝ) (L : ℕ) :=
  lastEvent (shellEvent x a b m L) L

theorem measurable_shellEvent (x : CellIndex d) (a b m : ℝ) (L s : ℕ) :
    MeasurableSet (shellEvent x a b m L s) := by
  unfold shellEvent
  split
  · exact measurable_badShell _ _ _ _ _
  · exact MeasurableSet.empty

theorem measurable_cellRadius (x : CellIndex d) (a b m : ℝ) (L : ℕ) :
    Measurable (cellRadius x a b m L) :=
  measurable_lastEvent _ _ (measurable_shellEvent _ _ _ _ _)

variable (p : unitInterval) (hd : 0 < d) {a b m : ℝ} {L : ℕ} (hL : 2 ≤ L)
  (hfix : ∀ s : ℕ, L ≤ s → ∀ w : CellIndex d, ∀ t ∈ Icc a b,
    (bondLaw d p).real {ω | t ∈ badBox ω w a b m s} ≤ Real.exp (-((s : ℝ)^stretch d)))
include hd hL hfix

theorem shellEvent_prob (x : CellIndex d) (s : ℕ) :
    (bondLaw d p).real (shellEvent x a b m L s) ≤
      shellCost d s * Real.exp (-((s : ℝ)^stretch d)) := by
  unfold shellEvent
  split
  · rename_i hs
    exact prob_badShell_le _ _ _ _ p hd (hL.trans hs) (Real.exp_pos _).le (hfix s hs)
  · rw [measureReal_empty]
    positivity

theorem cellRadius_moment {c : ℝ} (hc : c < 1) :
    ∃ C : ℝ, ∀ x : CellIndex d,
      Integrable (fun ω => Real.exp (c * (cellRadius x a b m L ω : ℝ)^stretch d)) (bondLaw d p) ∧
      (∫ ω, Real.exp (c * (cellRadius x a b m L ω : ℝ)^stretch d) ∂bondLaw d p) ≤ C := by
  let w (s : ℕ) := Real.exp (c * (s : ℝ)^stretch d)
  let g (s : ℕ) := (shellCost d s : ℝ) * Real.exp (-(1-c) * (s : ℝ)^stretch d)
  refine ⟨w L + ∑' n, g n, fun x => lastEvent_moment _ (measurable_shellEvent x a b m L)
    L w g (fun _ => (Real.exp_pos _).le) (summable_shell_cost hd (sub_pos.mpr hc)) ?_⟩
  intro s
  apply (mul_le_mul_of_nonneg_left (shellEvent_prob p hd hL hfix x s) (Real.exp_pos _).le).trans
  unfold g
  rw [mul_left_comm, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

end
end QuantumPercolation
