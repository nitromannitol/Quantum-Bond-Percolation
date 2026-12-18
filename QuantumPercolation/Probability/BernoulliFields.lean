import QuantumPercolation.Probability.BernoulliStar

/-! The star coupling with the shape field and activation field sampled
independently as entire fields. -/

open MeasureTheory ProbabilityTheory

namespace QuantumPercolation

/-- The product of two independent fields can be sampled either as two
fields or as independent pairs at each site. -/
theorem infinitePi_prod_map_zip {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (fun z i => (z.1 i, z.2 i)) =
      Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
  symm
  apply (Measure.isProjectiveLimit_infinitePi (fun i => (μ i).prod (ν i))).unique
  intro s
  let zip := (MeasurableEquiv.arrowProdEquivProdArrow α β ι).symm
  let zipS := (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm
  change (((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map zip).map s.restrict = _
  have hcomp : s.restrict ∘ zip =
      zipS ∘ Prod.map (s.restrict : (ι → α) → (s → α))
        (s.restrict : (ι → β) → (s → β)) := rfl
  rw [Measure.map_map (Finset.measurable_restrict s) zip.measurable, hcomp,
    ← Measure.map_map zipS.measurable (by fun_prop),
    ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact (measurePreserving_arrowProdEquivProdArrow α β s
    (fun i : s => μ i) (fun i : s => ν i)).symm.map_eq

/-- Sample the activation field independently of the entire nonempty-shape
field, then reconstruct the same joint law as the original open bonds
regrouped into odd stars. -/
theorem starShape_activate_fields_law {d : ℕ} (hd : 0 < d) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ((Measure.infinitePi (fun _ : OddSite d =>
      bernoulliMeasure true false (starActivation d p))).prod
      (Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p))).map
      (fun fields x => activateStar (fields.1 x, fields.2 x)) = (bondLaw d p).map bondStars := by
  letI := starShapeLaw_isProbabilityMeasure hd hp
  let zip := fun fields : (OddSite d → Bool) × (OddSite d → Star d) =>
    fun x => (fields.1 x, fields.2 x)
  let activate := fun pairs : OddSite d → Bool × Star d => fun x => activateStar (pairs x)
  change ((Measure.infinitePi _).prod (Measure.infinitePi _)).map (activate ∘ zip) = _
  have ha : Measurable activate := measurable_pi_lambda _ fun x =>
    (measurable_activateStar d).comp (measurable_pi_apply x)
  rw [← Measure.map_map ha (by dsimp [zip]; fun_prop)]
  exact (congrArg (Measure.map activate) (infinitePi_prod_map_zip
    (fun _ : OddSite d => bernoulliMeasure true false (starActivation d p))
    (fun _ : OddSite d => starShapeLaw d p))).trans (starShape_activate_product_law hd hp)

end QuantumPercolation
