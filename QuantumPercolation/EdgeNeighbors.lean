import QuantumPercolation.EdgeShift

/-! Transfer an envelope estimate through one even argument. -/
namespace QuantumPercolation
open LatticeProb Set ContinuousLinearMap
noncomputable section
variable {d L : ℕ}

def incidentSites (x : Site d) :=
  insert x ((Finset.univ.image fun i : Fin d => x + unit i) ∪
    (Finset.univ.image fun i : Fin d => x - unit i))

def oddNeighbors (x : Site d) :=
  (incidentSites x).preimage (oddEmbedding d) (oddEmbedding d).injective.injOn

theorem mem_oddNeighbors {i : CellIndex d} {x : Site d} :
    i ∈ oddNeighbors x ↔ oddEmbedding d i ∈ incidentSites x := Finset.mem_preimage

theorem norm_adjacency_incident (ω : Config d) {x : Site d} {v : Site d → ℂ}
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ y ∈ incidentSites x, y ≠ x → ‖v y‖ ≤ r) :
    ‖adjacency ω v x‖ ≤ 2 * d * r := by
  refine (norm_sum_le _ _).trans ?_
  have hp (i : Fin d) : x + unit i ≠ x := by
    intro he
    have := congrFun he i
    simp [LatticeProb.unit] at this
  have hn (i : Fin d) : x - unit i ≠ x := by
    intro he
    have := congrFun he i
    simp [LatticeProb.unit] at this
  refine le_trans (b := ∑ _i : Fin d, (r+r)) (Finset.sum_le_sum ?_) (by simp; ring_nf; exact le_rfl)
  intro i _
  apply (norm_add_le _ _).trans
  apply add_le_add
  · split
    · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))) (hp i)
    simpa using hr
  · split
    · exact h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))) (hn i)
    simpa using hr

theorem envelope_one_side (hd : 2 ≤ d) (hL : 1 ≤ L)
    (ω : Config d) (S : Resolution (H ω)) {x y : Site d} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ oddNeighbors x, S.envelope (Icc 0 (edgeWidth d L)) (oddEmbedding d i) y ≤ r) :
    S.envelope (Icc 0 (edgeWidth d L)) x y ≤ Real.sqrt 2 * r := by
  let I := Icc 0 (edgeWidth d L)
  have hh (z : Site d) (hz : z ∈ incidentSites x) (ho : IsOddSite z) :
      S.envelope I z y ≤ r := by
    obtain ⟨i,rfl⟩ := (mem_range_oddEmbedding z).mpr ho
    exact h i (mem_oddNeighbors.mpr hz)
  by_cases hx : IsOddSite x
  · exact (hh x (Finset.mem_insert_self _ _) hx).trans
      (le_mul_of_one_le_left hr (Real.one_le_sqrt.mpr (by norm_num)))
  haveI : Nonempty {f // Admissible I f} := ⟨⟨fun _ => 0, measurable_const, by simp⟩⟩
  obtain ⟨_,ha,hc⟩ := edge_bounds hd hL
  rw [S.envelope_symm]
  apply ciSup_le
  rintro ⟨f,hf⟩
  obtain ⟨g,hg,he⟩ := edge_shift ha ω S hf
  have hadj : adjoint (adjacencyOp ω) = adjacencyOp ω := adjacencyOp_selfAdjoint ω
  have hn := congrArg (fun u : Waves (Site d) => ‖inner ℂ (delta y) u‖) (he (delta x))
  change ‖inner ℂ (delta y) _‖ = ‖inner ℂ (delta y) _‖ at hn
  rw [inner_smul_right,inner_delta,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr ha),← adjoint_inner_left, S.adjoint _ _ hg.conjugate.bounded,
    ← adjoint_inner_left,hadj,norm_inner_symm,inner_delta,adjacencyOp_apply] at hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hr)
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr ha),mul_comm,hn]
  apply norm_adjacency_incident ω hr
  intro z hz hn
  have ho : IsOddSite z := by
    simp only [incidentSites,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hz
    rcases hz with rfl | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
    · exact (hn rfl).elim
    · exact (odd_add_unit x i).mpr hx
    · exact (odd_sub_unit x i).mpr hx
  exact (S.entry_le_envelope hg.conjugate z y).trans (hh z hz ho)

end
end QuantumPercolation
