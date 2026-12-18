import QuantumPercolation.Probability.ConditionalActualReadiness
import QuantumPercolation.InitialUniform

/-! Transfer the initial test bound from the odd-site shape measure to
the independent shape and activation records used by the freezing
recursion. -/

open LatticeProb MeasureTheory ProbabilityTheory Filter

namespace QuantumPercolation

variable {d : ℕ}

/-- The odd-site shape marginal of the actual cell-indexed input law. -/
theorem cellActivationLaw_map_shape (hd : 0 < d) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    (cellActivationLaw d p).map (fun w x => (w ((cellEquiv d).symm x)).2) = shapeLaw d p := by
  letI := starShapeLaw_isProbabilityMeasure hd hp
  let μ := fun _ : CellIndex d =>
    (bernoulliMeasure true false (starActivation d p)).prod (starShapeLaw d p)
  let f := fun w : CellIndex d → Bool × Star d => fun x => w ((cellEquiv d).symm x)
  let g := fun w : OddSite d → Bool × Star d => fun x => (w x).2
  have h := infinitePi_map_injective (μ := μ) (cellEquiv d).symm (cellEquiv d).symm.injective
  change (Measure.infinitePi μ).map (g ∘ f) = _
  rw [← Measure.map_map (by dsimp [g]; fun_prop) (by dsimp [f]; fun_prop)]
  change ((Measure.infinitePi μ).map f).map g = _
  rw [h]
  unfold g shapeLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
  simp [μ, Measure.map_snd_prod]

/-- Failure of a specified box test is measurable in the shape field,
because the full test depends on its finite incidence record. -/
theorem measurableSet_boxTest_failure (Q : Finset (OddSite d)) (O A : Set Q)
    (s : ℕ) (z m : ℝ) :
    MeasurableSet {b : Finite.StarPatterns d | ¬boxTest Q b O A s z m} := by
  classical
  let extend (w : Q → Star d) : Finite.StarPatterns d :=
    fun x => if hx : x ∈ Q then w ⟨x, hx⟩ else closedStar d
  let event : Set (Q → Star d) := {w | ¬boxTest Q (extend w) O A s z m}
  have hmeas : MeasurableSet event := (Set.toFinite _).measurableSet
  have he : {b : Finite.StarPatterns d | ¬boxTest Q b O A s z m} =
      Q.restrict ⁻¹' event := by
    ext b
    have hb : Finite.starIncidence Q b = Finite.starIncidence Q (extend (Q.restrict b)) := by
      ext i j
      simp [Finite.starIncidence_apply, extend, j.property]
    change ¬boxTest Q b O A s z m ↔ ¬boxTest Q (extend (Q.restrict b)) O A s z m
    simp only [boxTest, hb]
  rw [he]
  exact (Finset.measurable_restrict Q) hmeas

/-- The initial failure event for the actual freezing recursion depends
only on the shape marginal since stage zero has no frozen sites. -/
theorem cellActivationLaw_initial_failure_eq (hd : 0 < d) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (s : ℕ) (base : Site d) (hs : s ∈ Finset.Icc (scales 0) (100 * scales 0)) :
    (cellActivationLaw d p).real {w | failedActivationTest (fun y => (w y).2)
      (scales 0) z (rates 0)
      (activationFrozenStage scales rates z (fun y => (w y).2) (fun y => (w y).1) 0)
      (fun y => (w y).1) (s, base)} =
      (shapeLaw d p).real {b | ¬boxTest (Finite.oddCellSet (cellBox base s)) b
        ∅ Set.univ (scales 0) z (rates 0)} := by
  let f := fun w : CellIndex d → Bool × Star d => fun x => (w ((cellEquiv d).symm x)).2
  let event : Set (Finite.StarPatterns d) :=
    {b | ¬boxTest (Finite.oddCellSet (cellBox base s)) b ∅ Set.univ (scales 0) z (rates 0)}
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_Icc.mp hs
  have he : {w | failedActivationTest (fun y => (w y).2) (scales 0) z (rates 0)
      (activationFrozenStage scales rates z (fun y => (w y).2) (fun y => (w y).1) 0)
      (fun y => (w y).1) (s, base)} = f ⁻¹' event := by
    ext w
    have hO : testOccupied (cellBox base s) ∅ (fun y => (w y).1) = ∅ := by
      ext i; simp [testOccupied]
    have hA : testFree (cellBox base s) ∅ = Set.univ := by
      ext i; simp [testFree]
    simp only [failedActivationTest, hs₁, hs₂, true_and, activationFrozenStage, frozenStage, hA]
    change (¬boxTest (Finite.oddCellSet (cellBox base s)) (f w)
      (testOccupied (cellBox base s) ∅ (fun y => (w y).1)) Set.univ (scales 0) z (rates 0)) ↔
      ¬boxTest (Finite.oddCellSet (cellBox base s)) (f w) ∅ Set.univ (scales 0) z (rates 0)
    rw [hO]
  rw [he, ← map_measureReal_apply (by dsimp [f]; fun_prop) (measurableSet_boxTest_failure _ _ _ _ _ _)]
  change ((cellActivationLaw d p).map f).real event = _
  rw [cellActivationLaw_map_shape hd hp]

/-- Initial fixed-energy probability in exactly the form used by
`prob_activation_nonready_le` at stage zero. -/
theorem eventually_activation_initial_uniform (hd : 0 < d) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ N : ℕ, L ≤ N →
      ∀ scales : ℕ → ℕ, scales 0 = L →
      ∀ rates : ℕ → ℝ, rates 0 = initialRate d p →
      ∀ z ∈ squaredWindow d N, ∀ s ∈ Finset.Icc L (100 * L), ∀ base : Site d,
      (cellActivationLaw d p).real {w | failedActivationTest (fun y => (w y).2)
        (scales 0) z (rates 0)
        (activationFrozenStage scales rates z (fun y => (w y).2) (fun y => (w y).1) 0)
        (fun y => (w y).1) (s, base)} ≤ scaleError d L := by
  filter_upwards [initial_uniform hd hp hp'] with L hL
  intro N hN scales hscale rates hrate z hz s hs base
  rw [cellActivationLaw_initial_failure_eq hd hp scales rates z s base (by simpa [hscale] using hs)]
  rw [hscale, hrate]
  exact hL N hN base s hs z hz

end QuantumPercolation
