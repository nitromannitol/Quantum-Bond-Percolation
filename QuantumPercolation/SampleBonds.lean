import QuantumPercolation.StageEvents

/-! Reconstruct the independent bond configuration on the shape and activation space. -/
namespace QuantumPercolation
open MeasureTheory Finite
variable {d : ℕ}

def ungroupStars (b : OddSite d → Star d) : Config d :=
  fun i => b ((starBondEquiv d).symm i).1 ((starBondEquiv d).symm i).2

theorem measurable_ungroupStars : Measurable (@ungroupStars d) := by
  unfold ungroupStars
  fun_prop

def sampleBonds (w : CellSample d) : Config d :=
  ungroupStars fun i => activateStar (w ((cellEquiv d).symm i))

theorem sampleBonds_stars (w : CellSample d) :
    bondStars (sampleBonds w) = activatedStars (fun i => (w ((cellEquiv d).symm i)).2)
      (fun i => (w ((cellEquiv d).symm i)).1) := by
  funext i k
  simp only [bondStars,sampleBonds,ungroupStars,Equiv.symm_apply_apply,activatedStars]
  cases h : (w ((cellEquiv d).symm i)).1 <;> simp [activateStar,h,closedStar]

theorem sampleBonds_preserving (hd : 0 < d) {p : unitInterval} (hp : 0 < (p:ℝ)) :
    MeasurePreserving sampleBonds (cellActivationLaw d p) (bondLaw d p) := by
  have hm : Measurable (fun (w : CellSample d) i => activateStar (w ((cellEquiv d).symm i))) :=
    measurable_pi_lambda _ fun _ => (measurable_activateStar d).comp (measurable_pi_apply _)
  have he : @ungroupStars d ∘ bondStars = id := by
    funext ω i
    simp [ungroupStars,bondStars]
  refine ⟨measurable_ungroupStars.comp hm,?_⟩
  refine (Measure.map_map measurable_ungroupStars hm).symm.trans ?_
  rw [cellActivationLaw_map_stars hd hp,Measure.map_map measurable_ungroupStars (measurable_bondStars d),
    he,Measure.map_id]

end QuantumPercolation
