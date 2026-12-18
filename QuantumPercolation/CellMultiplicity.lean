import QuantumPercolation.CellSeries
import QuantumPercolation.FiniteTail
import QuantumPercolation.TranscendentalBox
import QuantumPercolation.ShellDecay

/-! One nonzero coordinate forces the far boxes to be good for the
whole eigenspace, without a union over energies. -/

namespace QuantumPercolation
open Filter Set
open scoped Topology
variable {d : ℕ} {ω : Config d} (S : Resolution (cellOperator ω))
  {z a b m : ℝ} (hd : 0 < d) (hm : 0 < m)
  (hz : Transcendental ℚ z) (hI : z ∈ Icc a b)

include S hd hz hI in
theorem eval_le_of_good_center {s : ℕ} (hs : 2 ≤ s)
    (hsurf : surface d s m + surface d s m ≤ Real.exp (-(m/8) * s))
    (x : CellIndex d) (hx : z ∉ badBox ω x a b m s)
    (u : Waves (CellIndex d))
    (hu : u ∈ Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ)) :
    ‖u x‖ ≤ Real.exp (-(m/8) * s) * ‖u‖ := by
  have hp : 0 < s := by omega
  rw [badBox, dif_pos hp] at hx
  have he := transcendental_box_le ω _ ⟨x,center_mem x hp⟩ S hz
    (Real.exp_pos _).le (a := a) (b := b) ⟨hI,hx⟩ hu
  exact he.trans (mul_le_mul_of_nonneg_right ((centered_surface hd x hs m).trans
    ((le_add_of_nonneg_right (surface_nonneg _ _ _)).trans hsurf)) (norm_nonneg _))

include S hd hm hz hI in
theorem eigenspace_tail (x : CellIndex d)
    (u : Waves (CellIndex d))
    (hu : u ∈ Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ)) (hx : u x ≠ 0)
    (L : ℕ) (hgood : ∀ y, L < cellDist x y →
      Disjoint (badBox ω x a b m (cellDist x y)) (badBox ω y a b m (cellDist x y))) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ y, N < cellDist x y →
      ∀ v ∈ Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ),
        ‖v y‖ ≤ Real.exp (-(m/8) * cellDist x y) * ‖v‖ := by
  have ht : Tendsto (fun s : ℕ => Real.exp (-(m/8) * s) * ‖u‖) atTop (𝓝 0) := by
    have he : Tendsto (fun s : ℕ => Real.exp (-(m/8) * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -(m/8) < 0))
    simpa using he.mul_const ‖u‖
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((surface_eventually d hm).and
    (ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))))
  refine ⟨max (max 2 L) N, by omega, ?_⟩
  intro y hy
  obtain ⟨hs,he⟩ := hN (cellDist x y) (by omega)
  have hb : z ∈ badBox ω x a b m (cellDist x y) := by
    by_contra hn
    exact he.not_ge (eval_le_of_good_center S hd hz hI (by omega) hs x hn u hu)
  exact eval_le_of_good_center S hd hz hI (by omega) hs y
    (disjoint_left.mp (hgood y (by omega)) hb)

end QuantumPercolation
