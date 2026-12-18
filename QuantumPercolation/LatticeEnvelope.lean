import QuantumPercolation.EdgeRadius

/-! The lattice multiplier estimate with the deterministic rate and the stated radius. -/
namespace QuantumPercolation
open LatticeProb Set
variable {d L : ℕ} {m : ℝ} (X : Calculus) (ω : Config d)

theorem envelope_odd (hd : 2 ≤ d) (hL : 1 ≤ L)
    (i j : CellIndex d) :
    (latticeResolution X ω).envelope (Icc 0 (edgeWidth d L))
      (oddEmbedding d i) (oddEmbedding d j) ≤
      (cellResolution X ω).envelope (squaredWindow d L) i j / 2 := by
  let I := Icc 0 (edgeWidth d L)
  haveI : Nonempty {f // Admissible I f} := ⟨⟨fun _ => 0, measurable_const, by simp⟩⟩
  apply ciSup_le
  rintro ⟨f,hf⟩
  have hh := (cellResolution X ω).entry_le_envelope (hf.lower_branch hd hL) i j
  rw [odd_block_identity X ω hd hL hf,norm_mul,Complex.norm_ofNat] at hh
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact hh

theorem lattice_envelope (hd : 2 ≤ d) (hL : 1 ≤ L) (hm : 0 < m)
    (R : CellIndex d → ℕ)
    (hc : ∀ i j, R i < cellDist i j → (cellResolution X ω).envelope (squaredWindow d L) i j ≤
      Real.exp (-(m/8) * cellDist i j))
    (x y : Site d) :
    (latticeResolution X ω).envelope (Icc 0 (edgeWidth d L)) x y ≤
      Real.exp (-(m/128) * max ((latticeDist x y:ℝ) - latticeRadius R x) 0) := by
  let S := latticeResolution X ω
  by_cases hxy : latticeDist x y ≤ latticeRadius R x
  · have hh : (latticeDist x y:ℝ) ≤ latticeRadius R x := by exact_mod_cast hxy
    rw [max_eq_right (sub_nonpos.mpr hh),mul_zero,Real.exp_zero]
    exact S.envelope_le_one _ _ _
  let A := Real.exp (-(m/128) * max ((latticeDist x y:ℝ) - latticeRadius R x) 0)
  have hA : 0 < A := Real.exp_pos _
  have hA' : Real.sqrt 2 * (Real.sqrt 2 * (A/2)) = A := by
    rw [← mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  refine le_trans (envelope_one_side hd hL ω S (by positivity : 0 ≤ Real.sqrt 2 * (A/2)) ?_)
    hA'.le
  intro i hi
  rw [S.envelope_symm]
  apply envelope_one_side hd hL ω S (by positivity : 0 ≤ A/2)
  intro j hj
  rw [S.envelope_symm]
  have h := incident_pair hi hj
  have hR : 3 + 2 * R i ≤ latticeRadius R x :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Finset.le_sup hi)) _
  refine (envelope_odd X ω hd hL i j).trans (div_le_div_of_nonneg_right
    ((hc i j (by omega)).trans (Real.exp_le_exp.mpr ?_)) (by norm_num))
  have hb : max ((latticeDist x y:ℝ) - latticeRadius R x) 0 ≤ 2*cellDist i j := by
    refine max_le (sub_le_iff_le_add.mpr ?_) (by positivity)
    exact_mod_cast (show latticeDist x y ≤ 2*cellDist i j + latticeRadius R x by omega)
  nlinarith [mul_le_mul_of_nonneg_left hb hm.le,
    mul_nonneg hm.le (Nat.cast_nonneg (α := ℝ) (cellDist i j))]

end QuantumPercolation
