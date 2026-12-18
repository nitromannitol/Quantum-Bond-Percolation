import QuantumPercolation.LayerGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Eventual numerical and geometric bounds for the Section 5 radial
strip schedule. -/

namespace QuantumPercolation

open Filter

theorem card_boxBall_le_cellBall {d : ℕ} {P : Finset (OddSite d)} (x : P) (r : ℕ) (hr : 1 ≤ r) :
    (boxBall x r).card ≤ (cellBall ((cellEquiv d).symm x.val) r).card := by
  classical
  let emb : P ↪ CellIndex d := ⟨fun i => (cellEquiv d).symm i.val,
    fun i j hij => Subtype.ext ((cellEquiv d).symm.injective hij)⟩
  rw [← Finset.card_map emb]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
  exact (mem_cellBall hr).mpr (boxBall_mem.mp hi)

theorem eventually_radial_scales {d : ℕ} (hd : 2 ≤ d) (q : unitInterval) :
    ∀ᶠ h : ℕ in atTop, let ρ := h^(d+1)
      4 ≤ ρ ∧ Real.exp (3/2) ≤ (ρ:ℝ) ∧ 44*Real.log (ρ:ℝ)+2 ≤ ρ ∧
      10*h*ρ^43 ≤ ρ^44 ∧
      (∀ P : Finset (OddSite d), ∀ x : P, (boxBall x (2*h)).card ≤ ρ) ∧
      1+2*Real.sqrt (((q:ℝ)*(1-(q:ℝ)))⁻¹) ≤ (ρ:ℝ) := by
  have hd' : 0 < d := by omega
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp (3/2))
  have hq := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (1+2*Real.sqrt (((q:ℝ)*(1-(q:ℝ)))⁻¹))
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop (44*(d+1)+2),
    eventually_ge_atTop (2^(d-1)*5^d), he, hq] with h hh hlog hcard hexp hq
  intro ρ
  have hρ : h ≤ ρ := Nat.le_self_pow (by omega) _
  have hρ₂ : h^2 ≤ ρ := Nat.pow_le_pow_right (by omega) (by omega)
  have hρr : (h:ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ₂r : (h:ℝ)^2 ≤ ρ := by exact_mod_cast hρ₂
  have hh' : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  refine ⟨by omega, hexp.trans hρr, ?_, ?_, ?_, hq.trans hρr⟩
  · have hlog' : (44*(d+1)+2 : ℝ) ≤ h := by exact_mod_cast hlog
    have hl : Real.log (h:ℝ) ≤ h := (Real.log_le_sub_one_of_pos hh').trans (by linarith)
    have hz : Real.log (ρ:ℝ) = (d+1 : ℕ) * Real.log (h:ℝ) := by
      change Real.log ((h^(d+1):ℕ):ℝ) = _
      push_cast
      rw [Real.log_pow]
      push_cast
      rfl
    rw [hz]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (44:ℝ)*(d+1) by positivity),
      mul_le_mul_of_nonneg_right hlog' hh'.le, show (1:ℝ) ≤ h by exact_mod_cast (show 1 ≤ h by omega)]
  · have hfactor : 10*h ≤ ρ := by
      refine le_trans ?_ hρ₂
      nlinarith
    calc
      _ ≤ ρ * ρ^43 := Nat.mul_le_mul_right _ hfactor
      _ = ρ^43 * ρ := Nat.mul_comm _ _
      _ = ρ^44 := (pow_succ ρ 43).symm
  · intro P x
    have hx := card_boxBall_le_cellBall x (2*h) (by omega)
    rw [card_cellBall _ _ hd' (by omega)] at hx
    refine hx.trans ?_
    calc
      _ ≤ 2^(d-1) * (5*h)^d := by gcongr; omega
      _ = (2^(d-1)*5^d)*h^d := by rw [mul_pow, mul_assoc]
      _ ≤ ρ := by
        change (2^(d-1)*5^d)*h^d ≤ h^(d+1)
        rw [pow_succ, Nat.mul_comm (h^d)]
        exact Nat.mul_le_mul_right _ hcard

end QuantumPercolation
