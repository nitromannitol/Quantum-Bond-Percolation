import QuantumPercolation.RefreshBits

/-! An adaptive subset can be redrawn when its identity does not depend on its bits. -/

namespace QuantumPercolation
open MeasureTheory
open scoped ENNReal
variable {ι α : Type} [Countable ι] [MeasurableSpace α]

theorem prob_refreshBits_le (μ : Measure Bool) (ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (pick : (ι → Bool × α) → Finset ι) (hP : ∀ S, MeasurableSet {w | pick w = S})
    (hstable : ∀ w v, pick (refreshBits (pick w) w v) = pick w)
    (E : Set (ι → Bool × α)) (hE : MeasurableSet E) {ε : ℝ≥0∞}
    (hb : ∀ w, (Measure.infinitePi (fun _ : ι => μ)) {v | refreshBits (pick w) w v ∈ E} ≤ ε) :
    (Measure.infinitePi (fun _ : ι => μ.prod ν)) E ≤ ε := by
  classical
  let P := Measure.infinitePi (fun _ : ι => μ.prod ν)
  let Q := Measure.infinitePi (fun _ : ι => μ)
  let F := fun S : Finset ι => {w | pick w = S} ∩ E
  let H := fun S => (fun z : (ι → Bool × α) × (ι → Bool) => refreshBits (S : Finset ι) z.1 z.2) ⁻¹' F S
  have hmeas (S) : MeasurableSet (H S) :=
    ((hP S).inter hE).preimage (measurable_refreshBits _)
  have he (S) : P (F S) = P.prod Q (H S) := by
    have hl := congrArg (fun m : Measure (ι → Bool × α) => m (F S)) (refreshBits_law (S : Set ι) μ ν)
    exact hl.symm.trans (Measure.map_apply (measurable_refreshBits _) ((hP S).inter hE))
  have hpick (S) (z) (hz : z ∈ H S) : pick z.1 = S := by
    have hh : pick (refreshBits S z.1 z.2) = S := hz.1
    have hv := hstable (refreshBits S z.1 z.2) (fun i => (z.1 i).1)
    rw [hh] at hv
    have hid : refreshBits S (refreshBits S z.1 z.2) (fun i => (z.1 i).1) = z.1 := by
      funext i
      by_cases hi : i ∈ S <;> simp [refreshBits,hi]
    rwa [hid] at hv
  have hd : Pairwise (fun S T => Disjoint (H S) (H T)) := by
    intro S T hn
    exact Set.disjoint_left.mpr fun z hs ht => hn ((hpick S z hs).symm.trans (hpick T z ht))
  have hc : E ⊆ ⋃ S, F S := fun w hw => Set.mem_iUnion.mpr ⟨pick w,rfl,hw⟩
  refine ((measure_mono hc).trans (measure_iUnion_le F)).trans ?_
  change (∑' S, P (F S)) ≤ ε
  simp_rw [he]
  rw [← measure_iUnion hd hmeas,Measure.prod_apply (MeasurableSet.iUnion hmeas)]
  refine le_trans (lintegral_mono (g := fun _ => ε) ?_) (by simp [P])
  intro w
  refine le_trans (measure_mono ?_) (hb w)
  intro v hv
  obtain ⟨S,hs⟩ := Set.mem_iUnion.mp (show (w,v) ∈ ⋃ S, H S from hv)
  change refreshBits (pick w) w v ∈ E
  rw [show pick w = S from hpick _ _ hs]
  exact hs.2

end QuantumPercolation
