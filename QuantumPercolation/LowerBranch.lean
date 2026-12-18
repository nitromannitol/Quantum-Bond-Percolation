import QuantumPercolation.SpectralParity

/-! Lower-edge multipliers on the odd block. -/
namespace QuantumPercolation
open Set LatticeProb
noncomputable section
variable {d L : ℕ} {f : ℝ → ℂ}

theorem Admissible.lower_branch (hd : 2 ≤ d) (hL : 1 ≤ L)
    (hf : Admissible (Icc 0 (edgeWidth d L)) f) :
    Admissible (squaredWindow d L) (fun t => f (2*d - Real.sqrt t)) := by
  refine ⟨hf.1.comp (by fun_prop : Measurable (fun t : ℝ => 2*(d:ℝ) - Real.sqrt t)),
    fun _ => hf.2.1 _,fun t ht => hf.2.2 _ ?_⟩
  intro he
  have hp : 0 ≤ t := by
    by_contra! hn
    rw [Real.sqrt_eq_zero_of_nonpos hn.le,sub_zero] at he
    exact (edge_bounds hd hL).2.1.not_ge he.2
  have hh := (squaredEnergy_bijOn hd hL).mapsTo he
  rw [squaredEnergy,sub_sub_cancel,Real.sq_sqrt hp] at hh
  exact ht hh

theorem lower_branch_comp (hd : 2 ≤ d) (hL : 1 ≤ L)
    (hf : Admissible (Icc 0 (edgeWidth d L)) f) :
    (fun t => f (2*d - Real.sqrt t)) ∘ squaredEnergy d = fun t => f t + f (4*d-t) := by
  funext t
  have he := (edge_bounds hd hL).2.1
  rw [Function.comp_apply,squaredEnergy,Real.sqrt_sq_eq_abs]
  rcases le_total t (2*(d:ℝ)) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),sub_sub_cancel,
      hf.2.2 (4*d-t) (fun h' => by linarith [h'.2]),add_zero]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),hf.2.2 t (fun h' => by linarith [h'.2]),zero_add]
    congr 1
    ring

theorem parity_delta_odd (i : CellIndex d) :
    parityUnitary d (delta (oddEmbedding d i)) = -delta (oddEmbedding d i) := by
  apply lp.ext
  funext x
  change paritySign x * delta (oddEmbedding d i) x = -delta (oddEmbedding d i) x
  by_cases hx : x = oddEmbedding d i
  · rw [hx,paritySign,if_pos (oddEmbedding_odd i),neg_one_mul]
  simp [delta,hx]

end
end QuantumPercolation
