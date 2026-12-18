import QuantumPercolation.GraphMoment
import QuantumPercolation.LatticeTheorem

/-! Recenter at any component vertex and convert both modes and multipliers. -/
namespace QuantumPercolation
open LatticeProb Set
variable {ι : Type} {d L : ℕ} {p : unitInterval} {ω : Config d} {A γ : ℝ}

theorem LatticeDecay.recenter {e : ι → Site d} {u : Waves ι} (h : LatticeDecay e γ u)
    (hg : 0 < γ) (a : Site d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖u x‖ ≤ C * Real.exp (-γ * latticeDist (e x) a) := by
  obtain ⟨C,hC,hdec⟩ := h
  refine ⟨C * Real.exp (γ*latticeDist 0 a),by positivity,fun x => (hdec x).trans ?_⟩
  have ht : (latticeDist (e x) a:ℝ) ≤ (latticeDist (e x) 0:ℝ) + latticeDist 0 a :=
    by exact_mod_cast latticeDist_triangle (e x) 0 a
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le

theorem PathComparison.graph_decay (hb : PathComparison A ω) (hA : 0 < A)
    (hg : 0 < γ) {a : Site d} {u : Waves (cluster ω a)}
    (h : LatticeDecay Subtype.val γ u) (b : cluster ω a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : cluster ω a, ‖u x‖ ≤ C * Real.exp (-(γ/A)*chemicalDist ω x b) := by
  obtain ⟨C,hC,hdec⟩ := h.recenter hg b
  refine ⟨C * Real.exp (γ/A*detourAllowance A ω b),by positivity,
    fun x => (hdec x).trans ?_⟩
  have ht := hb b x (by rw [cluster_eq_of_mem ω b.property]; exact x.property)
  rw [latticeDist_comm] at ht
  have he : chemicalDist ω x b = chemicalDist ω b x := SimpleGraph.dist_comm
  rw [he,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left ht (div_pos hg hA).le
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hA.ne'] at hh
  linarith

theorem PathComparison.envelope (hb : PathComparison A ω) (hA : 0 < A)
    (hm : 0 < edgeRate d p) (hev : EdgeEvent p L ω) (X : Calculus)
    (a : Site d) (x y : cluster ω a) :
    (componentResolution ω a X).envelope (Icc 0 (edgeWidth d L)) x y ≤
      Real.exp ((edgeRate d p/128)/A * (graphRadius A (edgeRadius p L) ω x - chemicalDist ω x y)) := by
  rw [component_envelope]
  refine (hev.envelope X x y).trans (Real.exp_le_exp.mpr ?_)
  have ht := hb x y (by rw [cluster_eq_of_mem ω x.property]; exact y.property)
  let γ := edgeRate d p/128
  have hg : 0 < γ := by unfold γ; positivity
  have hh := mul_le_mul_of_nonneg_left ht (div_pos hg hA).le
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hA.ne'] at hh
  change -γ * _ ≤ γ / A * _
  rw [graphRadius,mul_sub,mul_add,← mul_assoc,div_mul_cancel₀ _ hA.ne']
  linarith [mul_le_mul_of_nonneg_left
    (le_max_left ((latticeDist x.val y.val:ℝ) - edgeRadius p L ω x) 0) hg.le]

end QuantumPercolation
