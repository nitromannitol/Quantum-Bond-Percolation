import QuantumPercolation.Probability.ConditionalBoxTest
import QuantumPercolation.Probability.CountingChildBoxes
import QuantumPercolation.Probability.BernoulliFields

/-! Readiness for the actual failed activation tests under the independent
canonical shape and activation records. -/

open MeasureTheory ProbabilityTheory LatticeProb

namespace QuantumPercolation

variable {d : ℕ}

/-- Independent initial activation and shape records in cell coordinates. -/
noncomputable def cellActivationLaw (d : ℕ) (p : unitInterval) :
    Measure (CellIndex d → Bool × Star d) :=
  Measure.infinitePi (fun _ : CellIndex d =>
    (bernoulliMeasure true false (starActivation d p)).prod (starShapeLaw d p))

/-- The cell-indexed product records reconstruct precisely the canonical
unoriented bond law after grouping by odd stars. -/
theorem cellActivationLaw_map_stars (hd : 0 < d) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    (cellActivationLaw d p).map
      (fun w x => activateStar (w ((cellEquiv d).symm x))) = (bondLaw d p).map bondStars := by
  letI := starShapeLaw_isProbabilityMeasure hd hp
  have he := infinitePi_map_injective
    (μ := fun _ : CellIndex d =>
      (bernoulliMeasure true false (starActivation d p)).prod (starShapeLaw d p))
    (cellEquiv d).symm (cellEquiv d).symm.injective
  let f := fun w : CellIndex d → Bool × Star d => fun x => w ((cellEquiv d).symm x)
  let g := fun w : OddSite d → Bool × Star d => fun x => activateStar (w x)
  have hg : Measurable g := measurable_pi_lambda _ fun x =>
    (measurable_activateStar d).comp (measurable_pi_apply x)
  change (cellActivationLaw d p).map (g ∘ f) = _
  rw [← Measure.map_map hg (by dsimp [f]; fun_prop)]
  rw [cellActivationLaw, he]
  exact starShape_activate_product_law hd hp

private noncomputable def extendCellRecord (Q : Finset (CellIndex d)) (w : Q → Bool × Star d) :
    CellIndex d → Bool × Star d :=
  fun x => if hx : x ∈ Q then w ⟨x, hx⟩ else (false, closedStar d)

/-- The actual local exceptional-site event on the 1100h block. The
extension is only used to evaluate the test of the finite record. -/
noncomputable def activationBadRecord (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (n : ℕ) (x : CellIndex d) :
    Set (cellBall x (1100 * scales n) → Bool × Star d) :=
  {w | x ∈ activationBadSites scales rates z
    (fun y => (extendCellRecord (cellBall x (1100 * scales n)) w y).2)
    (fun y => (extendCellRecord (cellBall x (1100 * scales n)) w y).1) n}

theorem activationBadRecord_measurable (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (n : ℕ) (x : CellIndex d) : MeasurableSet (activationBadRecord scales rates z n x) :=
  (Set.toFinite _).measurableSet

theorem activationBadRecord_iff (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (hpos : ∀ n, 1 ≤ scales n) (hscale : ∀ n, 2 * scales n ≤ scales (n + 1))
    (n : ℕ) (x : CellIndex d) (w : CellIndex d → Bool × Star d) :
    (cellBall x (1100 * scales n)).restrict w ∈ activationBadRecord scales rates z n x ↔
      x ∈ activationBadSites scales rates z (fun y => (w y).2) (fun y => (w y).1) n := by
  apply activationBadSites_mem_congr_near scales rates z hpos hscale _ _ _ _ n x
  intro y hy
  have hy' : y ∈ cellBall x (1100 * scales n) := (mem_cellBall (by
    have hp := hpos n
    omega)).mpr hy
  simp [extendCellRecord, hy']

/-- At any predetermined site, union over the finite list of child tests
whose boxes contain that site. The bound is unconditional. -/
theorem prob_actualBadSite_le (p : unitInterval) (hd : 0 < d) (hp : 0 < (p : ℝ))
    (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ) (n : ℕ) (x : CellIndex d)
    (hpos : 1 ≤ scales n)
    (hfix : ∀ u ∈ Finset.Icc (scales n) (100 * scales n), ∀ base : Site d,
      (cellActivationLaw d p).real {w | failedActivationTest (fun y => (w y).2)
        (scales n) z (rates n)
        (activationFrozenStage scales rates z (fun y => (w y).2) (fun y => (w y).1) n)
        (fun y => (w y).1) (u, base)} ≤ scaleError d (scales n)) :
    (cellActivationLaw d p).real {w |
      x ∈ activationBadSites scales rates z (fun y => (w y).2) (fun y => (w y).1) n} ≤
        ((100 * scales n : ℕ) : ℝ) ^ (d + 1) * scaleError d (scales n) := by
  classical
  letI := starShapeLaw_isProbabilityMeasure hd hp
  letI : IsProbabilityMeasure (cellActivationLaw d p) := by unfold cellActivationLaw; infer_instance
  let P := cellActivationLaw d p
  let tests := childTestsAt x (scales n)
  let event (Q : ℕ × Site d) : Set (CellIndex d → Bool × Star d) :=
    {w | failedActivationTest (fun y => (w y).2) (scales n) z (rates n)
      (activationFrozenStage scales rates z (fun y => (w y).2) (fun y => (w y).1) n)
      (fun y => (w y).1) Q}
  calc
    _ ≤ P.real (⋃ Q ∈ tests, event Q) := by
      refine measureReal_mono ?_ (measure_ne_top P _)
      intro w hw
      obtain ⟨⟨u, base⟩, hx, hfail⟩ := hw
      have hrange : scales n ≤ u ∧ u ≤ 100 * scales n := ⟨hfail.1, hfail.2.1⟩
      have hcell : x ∈ cellBox base u := by simpa only [scaleChildBox, if_pos hrange, Finset.mem_coe] using hx
      exact Set.mem_iUnion₂.mpr ⟨(u, base), (mem_childTestsAt x _ u base).mpr
        ⟨hrange.1, hrange.2, hcell⟩, hfail⟩
    _ ≤ ∑ Q ∈ tests, P.real (event Q) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ tests, scaleError d (scales n) := by
      apply Finset.sum_le_sum
      intro Q hQ
      have hr := (mem_childTestsAt x _ Q.1 Q.2).mp hQ
      exact hfix Q.1 (Finset.mem_Icc.mpr ⟨hr.1, hr.2.1⟩) Q.2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast card_childTestsAt_le x hpos

/-- The readiness estimate of Section 4.4 for the actual activation freezing
history. The previous-scale per-child probability is its only random
input. The local packing and the disjoint-record probability are proved
above and used before conditioning on the history. -/
theorem prob_activation_nonready_le (p : unitInterval) (hd : 0 < d) (hp : 0 < (p : ℝ))
    (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ) (n : ℕ)
    (hpos : ∀ j, 1 ≤ scales j) (hscale : ∀ j, 2 * scales j ≤ scales (j + 1))
    (hlarge : 2 ^ (d - 1) * 6001 ^ d ≤ scales n) (parentPlus : Finset (CellIndex d))
    (hfix : ∀ u ∈ Finset.Icc (scales n) (100 * scales n), ∀ base : Site d,
      (cellActivationLaw d p).real {w | failedActivationTest (fun y => (w y).2)
        (scales n) z (rates n)
        (activationFrozenStage scales rates z (fun y => (w y).2) (fun y => (w y).1) n)
        (fun y => (w y).1) (u, base)} ≤ scaleError d (scales n))
    (hs : ((scales (n + 1) : ℝ) ^ stretch d) ≤ 2 * (((scales n ^ (d + 1)) ^ 15 : ℕ) : ℝ))
    (hbase : (parentPlus.card : ℝ) * (((100 * scales n : ℕ) : ℝ) ^ (d + 1) *
      scaleError d (scales n)) ≤ Real.exp (-4)) :
    (cellActivationLaw d p).real {w | (scales n ^ (d + 1)) ^ 16 <
      (activationBadSites scales rates z (fun y => (w y).2) (fun y => (w y).1) n ∩
        parentPlus).encard} ≤ scaleError d (scales (n + 1)) / 2 := by
  classical
  letI := starShapeLaw_isProbabilityMeasure hd hp
  letI : IsProbabilityMeasure (cellActivationLaw d p) := by unfold cellActivationLaw; infer_instance
  let law := fun _ : CellIndex d =>
    (bernoulliMeasure true false (starActivation d p)).prod (starShapeLaw d p)
  let V := fun w : CellIndex d → Bool × Star d =>
    activationBadSites scales rates z (fun y => (w y).2) (fun y => (w y).1) n
  let localEvent := activationBadRecord (d := d) scales rates z n
  let pbad := ((100 * scales n : ℕ) : ℝ)^ (d+1) * scaleError d (scales n)
  have hlocal (x : CellIndex d) :
      (Measure.infinitePi law).real {w : CellIndex d → Bool × Star d |
        (cellBall x (1100 * scales n)).restrict w ∈ localEvent x}
        ≤ pbad := by
    have he : {w : CellIndex d → Bool × Star d |
        (cellBall x (1100 * scales n)).restrict w ∈ localEvent x} = {w | x ∈ V w} := by
      ext w
      exact activationBadRecord_iff scales rates z hpos hscale n x w
    rw [he]
    exact prob_actualBadSite_le p hd hp scales rates z n x (hpos n) hfix
  have hbound := measureReal_cell_nonready_le law hd (hpos n) hlarge parentPlus localEvent
    (activationBadRecord_measurable scales rates z n) (by unfold pbad scaleError; positivity)
    (fun _ hx => hlocal _) hs hbase
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hbound
  intro w hw
  let failed := parentPlus.filter (fun x => x ∈ V w)
  refine ⟨failed, ?_, ?_⟩
  · intro x
    exact Finset.mem_filter.trans (and_congr_right fun _ =>
      (activationBadRecord_iff scales rates z hpos hscale n x w).symm)
  · have he : (V w ∩ (parentPlus : Set (CellIndex d))).encard = failed.card := by
      rw [← Set.encard_coe_eq_coe_finsetCard failed]
      congr 1
      ext x
      simp [failed, and_comm]
    change ((scales n ^ (d + 1)) ^ 16 : ℕ) < (V w ∩ (parentPlus : Set (CellIndex d))).encard at hw
    rw [he] at hw
    exact_mod_cast hw

end QuantumPercolation
