import Mathlib.Probability.Independence.InfinitePi

/-! Independence of deterministic disjoint blocks in the product space. -/

open MeasureTheory ProbabilityTheory

namespace QuantumPercolation

variable {ι I γ : Type*} [MeasurableSpace γ]

/-- Restrict an infinite product to the image of any injected coordinate
family and label the resulting product by that family. -/
theorem infinitePi_map_injective {μ : ι → Measure γ} [∀ i, IsProbabilityMeasure (μ i)]
    (f : I → ι) (hf : Function.Injective f) :
    (Measure.infinitePi μ).map (fun w j => w (f j)) =
      Measure.infinitePi (fun j => μ (f j)) := by
  let e := Equiv.ofInjective f hf
  let k := MeasurableEquiv.piCongrLeft (fun _ : I => γ) e.symm
  have hsplit : (fun w : ι → γ => fun j => w (f j)) =
      k ∘ (Set.range f).restrict := by
    funext w j
    simp [Function.comp_apply, k, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, e]
  rw [hsplit, ← Measure.map_map k.measurable (by fun_prop), Measure.infinitePi_map_restrict']
  have hre : (fun i : Set.range f => μ (f (e.symm i))) = fun i : Set.range f => μ i.val := by
    funext i
    exact congrArg μ (congrArg Subtype.val (e.apply_symm_apply i))
  rw [← hre]
  exact Measure.infinitePi_map_piCongrLeft (fun j : I => μ (f j)) e.symm

/-- Disjoint deterministic coordinate blocks give independent random variables.
The injectivity condition says every coordinate belongs to at most one block
and appears only once within the block. -/
theorem iIndepFun_infinitePi_blocks {κ : I → Type*}
    {μ : ι → Measure γ} [∀ i, IsProbabilityMeasure (μ i)]
    (index : (i : I) → κ i → ι)
    (hinj : Function.Injective (fun j : (i : I) × κ i => index j.1 j.2)) :
    iIndepFun (fun i (w : ι → γ) j => w (index i j)) (Measure.infinitePi μ) := by
  let X := fun i (w : ι → γ) j => w (index i j)
  have hX (i : I) : Measurable (X i) := by dsimp [X]; fun_prop
  have hrow (i : I) : (Measure.infinitePi μ).map (X i) =
      Measure.infinitePi (fun j => μ (index i j)) :=
    infinitePi_map_injective (index i) (fun a b hab =>
      eq_of_heq (Sigma.mk.inj_iff.mp (hinj (show index i a = index i b from hab))).2)
  change iIndepFun X _
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX]
  simp only [hrow]
  let f : ((i : I) × κ i) → ι := fun j => index j.1 j.2
  let curry := MeasurableEquiv.piCurry (fun (i : I) (_ : κ i) => γ)
  have hsplit : (fun w i => X i w) = curry ∘ (fun w j => w (f j)) := by
    funext w i j
    rfl
  rw [hsplit, ← Measure.map_map curry.measurable (by fun_prop), infinitePi_map_injective f hinj]
  exact Measure.infinitePi_map_piCurry (fun i j => μ (index i j))

/-- In particular, two finite disjoint sets of input coordinates give
independent restrictions of the random configuration. -/
theorem indepFun_infinitePi_restrict {μ : ι → Measure γ} [∀ i, IsProbabilityMeasure (μ i)]
    (S T : Finset ι) (hdisj : Disjoint S T) :
    IndepFun (fun w : ι → γ => S.restrict w) (fun w : ι → γ => T.restrict w)
      (Measure.infinitePi μ) := by
  exact iIndepFun.indepFun_finset S T hdisj
    (iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id))
    (fun i => measurable_pi_apply i)

end QuantumPercolation
