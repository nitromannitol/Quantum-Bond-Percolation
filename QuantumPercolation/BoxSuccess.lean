import QuantumPercolation.BoundarySmall
import QuantumPercolation.TestedBox
import QuantumPercolation.SampleBonds

/-! The successful test precludes each pole and each threshold failure. -/
namespace QuantumPercolation
open Filter Finite
variable {d : ℕ} {mstar : ℝ}

theorem eventually_good_box (hd : 0 < d) (hm : 0 < mstar) :
    ∀ᶠ s : ℕ in atTop, ∀ (w : CellSample d) (x : CellIndex d) (a b z m : ℝ), mstar ≤ m →
      ∀ F : Set (CellIndex d), diameterBound F s →
      let C := centerBox x s
      boxTest (oddCellSet C) (fun i => (w ((cellEquiv d).symm i)).2)
        (testOccupied C F (fun i => (w i).1)) (testFree C F) s z m →
      z ∉ badBox (sampleBonds w) x a b mstar s := by
  classical
  filter_upwards [eventually_boundary_small hd hm,eventually_child_margin,
    eventually_ge_atTop 2] with s hsmall hmargin hs
  intro w x a b z m hle F hf C ht hbad
  have hp : 0 < s := by omega
  let ω := sampleBonds w
  let X : C := ⟨x,center_mem x hp⟩
  have hh (j : innerBoundary C) :=
    tested_box_entry F hf (fun i => (w i).1) _ ω (sampleBonds_stars w) ht X j (by
      have h := center_boundary_distance (x := x) (s := s) j.property
      rw [cellDist_comm] at h
      change _ < cellDist j.val x
      omega)
  have hn : z ∉ boxPoles ω C X := by
    intro hz
    obtain ⟨ht',j,hj⟩ := Finset.mem_filter.mp hz
    exact hj ((hh j).1 ht')
  rw [badBox,dif_pos hp] at hbad
  apply (hsmall x (boundaryColumn (boxPoles ω C X) (boxTrace ω C X) z) ?_).not_ge
  · exact (boundaryPolynomial_regular _ _ hn _).mp hbad.2
  intro j
  refine (hh j).2.trans (Real.exp_le_exp.mpr ?_)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) _

end QuantumPercolation
