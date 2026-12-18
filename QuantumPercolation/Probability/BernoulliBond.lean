import QuantumPercolation.Parity
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! Independent unoriented bonds and the regrouping into independent odd stars. -/

open MeasureTheory ProbabilityTheory

namespace QuantumPercolation

/-- The product law on unoriented nearest-neighbor lattice bonds. -/
noncomputable def bondLaw (d : ℕ) (p : unitInterval) : Measure (Config d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

instance (d : ℕ) (p : unitInterval) : IsProbabilityMeasure (bondLaw d p) := by
  unfold bondLaw
  infer_instance

theorem bondLaw_eval (d : ℕ) (p : unitInterval) (e : Bond d) :
    (bondLaw d p).map (fun ω => ω e) = bernoulliMeasure true false p :=
  Measure.infinitePi_map_eval _ e

theorem bondLaw_iIndepFun (d : ℕ) (p : unitInterval) :
    iIndepFun (fun (e : Bond d) (ω : Config d) => ω e) (bondLaw d p) := by
  unfold bondLaw
  exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

/-- Directions of incident bonds at an odd site. A true sign points in the
positive coordinate direction. -/
abbrev StarDirection (d : ℕ) := Fin d × Bool

abbrev Star (d : ℕ) := StarDirection d → Bool

/-- Within one odd star all 2d bonds are independent. -/
noncomputable def starLaw (d : ℕ) (p : unitInterval) : Measure (Star d) :=
  Measure.infinitePi (fun _ : StarDirection d => bernoulliMeasure true false p)

instance (d : ℕ) (p : unitInterval) : IsProbabilityMeasure (starLaw d p) := by
  unfold starLaw
  infer_instance

/-- Read all the incident bonds at each odd site. Each unoriented bond
appears in exactly one star by starBondEquiv. -/
def bondStars {d : ℕ} (ω : Config d) (x : OddSite d) : Star d :=
  fun i => ω (starBondEquiv d (x, i))

theorem measurable_bondStars (d : ℕ) : Measurable (@bondStars d) := by
  unfold bondStars
  fun_prop

theorem bondLaw_map_bondStars (d : ℕ) (p : unitInterval) :
    (bondLaw d p).map bondStars = Measure.infinitePi (fun _ : OddSite d => starLaw d p) := by
  let μ := fun _ : OddSite d × StarDirection d => bernoulliMeasure true false p
  let f := MeasurableEquiv.piCongrLeft (fun _ : OddSite d × StarDirection d => Bool)
    (starBondEquiv d).symm
  let g := MeasurableEquiv.curry (OddSite d) (StarDirection d) Bool
  have h₁ : (bondLaw d p).map f = Measure.infinitePi μ :=
    Measure.infinitePi_map_piCongrLeft μ (starBondEquiv d).symm
  have h₂ : (Measure.infinitePi μ).map g = Measure.infinitePi (fun _ : OddSite d => starLaw d p) :=
    Measure.infinitePi_map_curry (fun (_ : OddSite d) (_ : StarDirection d) =>
      bernoulliMeasure true false p)
  have hf : @bondStars d = g ∘ f := by
    funext ω x i
    simp [g, f, bondStars, MeasurableEquiv.coe_curry, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft, Equiv.piCongrLeft', Function.curry]
  rw [hf, ← Measure.map_map g.measurable f.measurable, h₁, h₂]

end QuantumPercolation
