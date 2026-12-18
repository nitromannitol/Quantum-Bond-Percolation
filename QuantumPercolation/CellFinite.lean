import QuantumPercolation.CellMultiplicity

/-! Finite multiplicity at every transcendental cell eigenvalue on a single event. -/

namespace QuantumPercolation
open Set Filter MeasureTheory
variable {d : ℕ} {a b m z : ℝ} {ω : Config d}

theorem cell_finite_multiplicity (S : Resolution (cellOperator ω))
    (hd : 0 < d) (hm : 0 < m) (hz : Transcendental ℚ z) (hI : z ∈ Icc a b)
    (hgood : ∀ x : CellIndex d, ∃ L : ℕ, ∀ y, L < cellDist x y →
      Disjoint (badBox ω x a b m (cellDist x y)) (badBox ω y a b m (cellDist x y))) :
    FiniteDimensional ℂ (Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ)) := by
  let V := Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ)
  by_cases hV : V = ⊥
  · change FiniteDimensional ℂ V
    rw [hV]
    infer_instance
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨x,hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! h
    exact hne (lp.ext (funext h))
  obtain ⟨L,hL⟩ := hgood x
  obtain ⟨N,hN,ht⟩ := eigenspace_tail S hd hm hz hI x u hu hx L hL
  refine finiteDimensional_of_tail V (cellBall x N)
    (summable_cell_exp hd x (by positivity : 0 < 2*(m/8))) ?_
  intro y hy v hv
  have he := pow_le_pow_left₀ (norm_nonneg _) (ht y (lt_of_not_ge (mt (mem_cellBall hN).mpr hy)) v hv) 2
  rw [mul_pow, ← Real.exp_nat_mul] at he
  rw [show (2 : ℕ) * (-(m / 8) * (cellDist x y : ℝ)) =
      -(2 * (m / 8)) * (cellDist x y : ℝ) by push_cast; ring] at he
  exact he

theorem ae_cell_finite_multiplicity (p : unitInterval) (hd : 0 < d) (hm : 0 < m)
    {L : ℕ} (hL : 2 ≤ L)
    (hfix : ∀ s : ℕ, L ≤ s → ∀ w : CellIndex d, ∀ t ∈ Icc a b,
      (bondLaw d p).real {ω | t ∈ badBox ω w a b m s} ≤ Real.exp (-((s : ℝ)^stretch d))) :
    ∀ᵐ ω ∂bondLaw d p, ∀ _S : Resolution (cellOperator ω), ∀ z ∈ Icc a b,
      Transcendental ℚ z →
      FiniteDimensional ℂ (Module.End.eigenspace (cellOperator ω).toLinearMap (z : ℂ)) := by
  filter_upwards [ae_disjoint_beyond p hd hL hfix] with ω hω
  intro S z hz ht
  exact cell_finite_multiplicity S hd hm ht hz fun x => ⟨_, hω x⟩

end QuantumPercolation
