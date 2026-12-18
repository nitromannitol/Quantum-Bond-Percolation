import QuantumPercolation.BoxSuccess
import QuantumPercolation.StageInduction
import QuantumPercolation.BoxPairs

/-! The fixed energy estimate on the original bond law. -/
namespace QuantumPercolation
open MeasureTheory Filter LatticeProb
variable {d : ℕ} {p : unitInterval}

theorem measurable_badBox_mem (x : CellIndex d) (a b m z : ℝ) {s : ℕ} (hs : 0 < s) :
    MeasurableSet {ω | z ∈ badBox ω x a b m s} := by
  simp only [badBox,dif_pos hs]
  let C := centerBox x s
  let X : C := ⟨x,center_mem x hs⟩
  let U := {v | z ∈ polynomialBad a b (recordPolynomial C X (boxThreshold m s) v)}
  have h : MeasurableSet (bondBoxRecord (Finite.oddCellSet C) ⁻¹' U) :=
    (measurable_bondBoxRecord _) (Set.toFinite U).measurableSet
  simpa only [U,Set.preimage_setOf_eq,polynomial_of_record] using h

def FixedBound (d : ℕ) (p : unitInterval) (N : ℕ) (m : ℝ) : Prop :=
  ∀ s : ℕ, N ≤ s → ∀ x : CellIndex d, ∀ z ∈ squaredWindow d N,
    (bondLaw d p).real {ω | z ∈ badBox ω x (gammaTop d - ((N : ℝ) ^ 5)⁻¹) (gammaTop d) m s} ≤
      scaleError d s

theorem eventually_fixed_bound_of_scale (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∀ᶠ N : ℕ in atTop, ScaleConclusion d p N → FixedBound d p N (initialRate d p / 2) := by
  have hd' : 0 < d := by omega
  have hm := half_pos (initialRate_bounds hd' hp hp').1
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_good_box hd' hm)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1,
    scale_coverage (scalePower_two hd)] with N hN hn hcover
  intro hscale s hs x z hz
  obtain ⟨L,hl,n,rfl⟩ := hcover s hs
  obtain ⟨hmn,_,hdiam,hb⟩ := hscale L hl z hz n
  let m := scaleRate L (initialRate d p)
  let c : Site d := fun i => x.1 i - (L n : ℤ) / 2
  have hp' := sampleBonds_preserving hd' hp
  have hs' : 0 < L n := hn.trans hs
  rw [measureReal_def,← hp'.map_eq,Measure.map_apply hp'.measurable
    (measurable_badBox_mem x _ _ _ z hs'),← measureReal_def]
  letI := starShapeLaw_isProbabilityMeasure hd' hp
  letI : IsProbabilityMeasure (cellActivationLaw d p) := by unfold cellActivationLaw; infer_instance
  refine le_trans (measureReal_mono ?_) (hb (L n) (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩) c)
  intro w hw
  refine ⟨le_rfl,by dsimp; omega,fun ht => ?_⟩
  exact hk (L n) (hN.trans hs) w x _ _ z (m n) hmn _ (hdiam _ _) ht hw

end QuantumPercolation
