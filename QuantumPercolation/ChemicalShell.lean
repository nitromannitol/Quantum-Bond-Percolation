import QuantumPercolation.ChemicalInput

/-! Translated excess events and the union bound on sup-norm shells. -/
namespace QuantumPercolation
open MeasureTheory Filter LatticeProb Set Finite
noncomputable section
variable {d : ℕ} {p : unitInterval} {a c : ℝ} {K : ℕ}

theorem detour_translate (x y : Site d) (r : ℝ) :
    (bondLaw d p).real (detour x y r) ≤ (bondLaw d p).real (detour 0 (y-x) r) := by
  have he := Measure.map_apply (μ := bondLaw d p) (measurable_translateConfig x)
    (measurable_detour 0 (y-x) r)
  rw [bondLaw_map_translate] at he
  unfold Measure.real
  rw [he]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  rintro ω ⟨hy,hr⟩
  let e : (openGraph (translateConfig x ω)) ≃g (openGraph ω) :=
    { Equiv.addRight x with
      map_rel_iff' := fun {u v} => (openGraph_adj_translate_iff x (translate_reads x ω) u v).symm }
  have ht : (openGraph (translateConfig x ω)).Reachable 0 (y-x) := by
    apply (SimpleGraph.Iso.reachable_iff (φ := e)).mp
    change (openGraph ω).Reachable (0+x) (y-x+x)
    rwa [zero_add,sub_add_cancel]
  refine ⟨ht,hr.trans_le ?_⟩
  obtain ⟨q,hq⟩ := ht.exists_walk_length_eq_dist
  have hh := SimpleGraph.dist_le (q.map e.toHom)
  rw [SimpleGraph.Walk.length_map,hq] at hh
  change (openGraph ω).dist (0+x) (y-x+x) ≤ _ at hh
  rw [zero_add,sub_add_cancel] at hh
  exact_mod_cast hh

def detourShell (A : ℝ) (x : Site d) (n : ℕ) : Set (Config d) :=
  ⋃ y ∈ (largeCubeFinset x n).filter (fun y => latticeDist x y = n), detour x y (A*n)

theorem measurable_detourShell (A : ℝ) (x : Site d) (n : ℕ) :
    MeasurableSet (detourShell A x n) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurable_detour _ _ _

theorem detourShell_bound (ha : 1 ≤ a) (hc : 0 < c)
    (h : ∀ y : Site d, K ≤ latticeOne y →
      (bondLaw d p).real (detour 0 y (a*latticeOne y)) ≤ Real.exp (-c*latticeOne y))
    (x : Site d) {n : ℕ} (hn : K ≤ n) :
    (bondLaw d p).real (detourShell (a*d) x n) ≤ ((2*n+1)^d:ℕ) * Real.exp (-c*n) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  let s := (largeCubeFinset x n).filter (fun y => latticeDist x y = n)
  calc
    _ ≤ ∑ _ ∈ s, Real.exp (-c*n) := by
      refine Finset.sum_le_sum fun y hy => ?_
      obtain ⟨hl,hu⟩ := latticeOne_bounds x y
      rw [(Finset.mem_filter.mp hy).2] at hl hu
      have ht : a * latticeOne (y-x) ≤ a * d * n := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by linarith)
      apply (detour_translate x y _).trans
      refine (measureReal_mono (μ := bondLaw d p) (s₂ := detour 0 (y-x) (a*latticeOne (y-x))) ?_).trans
        ((h _ (hn.trans hl)).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (by exact_mod_cast hl) (by linarith))))
      exact fun _ hω => ⟨hω.1,ht.trans_lt hω.2⟩
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← card_largeCubeFinset x n]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)

end
end QuantumPercolation
