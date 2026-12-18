import QuantumPercolation.Finite.CubePattern

/-! The cube corners connect all their internal vertices to the
common attachment vertex through open internal bonds. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n : ℕ}

/-- Every site in an all-open cube is connected to its all-zero
corner, by decreasing the sum of the cube coordinates. -/
theorem CubeInternalBonds.reachable_corner {ω : Config d} {e : CubeIndex d n ↪ Site d}
    (h : CubeInternalBonds ω e) (hn : 0 < n) (x : CubeIndex d n) :
    (openGraph ω).Reachable (e (cubeCorner d n hn)) (e x) := by
  let height : CubeIndex d n → ℕ := fun y => ∑ i, (y i).val
  have hh (k : ℕ) : ∀ y : CubeIndex d n, height y = k →
      (openGraph ω).Reachable (e (cubeCorner d n hn)) (e y) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro y hy
      by_cases hk : k = 0
      · have hz : y = cubeCorner d n hn := by
          funext i
          apply Fin.ext
          have hsum : ∑ j, (y j).val = 0 := hy.trans hk
          exact (Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ => Nat.zero_le (y j).val)).mp hsum i (Finset.mem_univ i)
        rw [hz]
      · have hpos : ∃ i, 0 < (y i).val := by
          by_contra! hall
          apply hk
          rw [← hy]
          apply Finset.sum_eq_zero
          intro i _
          exact Nat.eq_zero_of_le_zero (hall i)
        obtain ⟨i, hi⟩ := hpos
        obtain ⟨z, hz⟩ := (cubeSite_sub_unit_mem_range y i).mpr hi
        have hcoord (j : Fin d) : (y j).val = (z j).val + (if j = i then 1 else 0) := by
          have hc := congrFun hz j
          by_cases hj : j = i
          · subst j
            simp [cubeSite, unit] at hc ⊢
            omega
          · simp [cubeSite, unit, hj] at hc ⊢
            exact_mod_cast hc.symm
        have hheight : height y = height z + 1 := by
          change ∑ j, (y j).val = (∑ j, (z j).val) + 1
          simp only [hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have hreach := ih (height z) (by omega) z rfl
        have hadj : (lattice d).Adj (cubeSite z) (cubeSite y) :=
          ⟨i, Or.inl (sub_eq_iff_eq_add.mp hz.symm)⟩
        exact hreach.trans (((h z y).mpr hadj).reachable)
  exact hh (height x) x rfl

/-- Both attached cubes are entirely in the open component of their
common attachment vertex. -/
theorem ReflectedCubePattern.subset_cluster {ω : Config d} {c : Site d} {axis : Fin d}
    {hn : 0 < n} (h : ReflectedCubePattern ω c axis n hn) :
    Set.range (positiveCube c axis : CubeIndex d n ↪ Site d) ∪
      Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d) ⊆ cluster ω c := by
  intro x hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ((h.positiveAttach c (not_mem_positiveCube c axis) (cubeCorner d n hn)).mpr
      ⟨rfl, rfl⟩).reachable.trans (h.positiveInternal.reachable_corner hn i)
  · exact ((h.negativeAttach c (not_mem_reflectedCube c axis) (cubeCorner d n hn)).mpr
      ⟨rfl, rfl⟩).reachable.trans (h.negativeInternal.reachable_corner hn i)

end QuantumPercolation.Finite
