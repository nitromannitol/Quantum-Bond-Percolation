import QuantumPercolation.Probability.MultiplierPartition
import QuantumPercolation.Probability.MultiplierExpectation

/-! The full Borel envelope is a supremum over finite partitions of a
fixed countable algebra, so it is measurable in the lattice configuration. -/

namespace QuantumPercolation

open MeasureTheory Set Filter LatticeProb
open scoped ENNReal symmDiff Function

theorem approximate_interval_partition {α : Type} [Fintype α] (μ : Measure ℝ)
    [IsFiniteMeasure μ] {I : Set ℝ} (hI : MeasurableSet I)
    (A : α → Set ℝ) (ha : ∀ i, MeasurableSet (A i)) (hi : ∀ i, A i ⊆ I)
    (hd : Pairwise (Disjoint on A)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : α → Set ℝ, (∀ i, B i ∈ intervalAlgebra I) ∧ (∀ i, B i ⊆ I) ∧
      Pairwise (Disjoint on B) ∧ ∀ i, μ.real (A i ∆ B i) ≤ δ := by
  classical
  let C := intervalAlgebra I
  have hC : IsSetAlgebra C := intervalAlgebra_isSetAlgebra _
  have hgen := intervalAlgebra_generates hI
  have hdense : μ.MeasureDense C :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ hC hgen
  let η := δ / (Fintype.card α + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  choose V hV hVerr using fun i => hdense.approx (A i) (ha i) (measure_ne_top _ _) η hη
  let D := ⋃ i, A i ∆ V i
  have hD : μ.real D ≤ δ := by
    calc
      _ ≤ ∑ i, μ.real (A i ∆ V i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : α, η := Finset.sum_le_sum fun i _ => by
        apply le_of_lt
        have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
          ENNReal.ofReal_ne_top).mpr (hVerr i)
        rwa [ENNReal.toReal_ofReal hη.le] at h
      _ = (Fintype.card α:ℝ)*η := by simp
      _ ≤ δ := by
        dsimp [η]
        have h : (0:ℝ) < Fintype.card α + 1 := by positivity
        rw [← mul_div_assoc, div_le_iff₀ h]
        nlinarith
  let B (i : α) := (V i ∩ I) \ ⋃ j ∈ Finset.univ.erase i, V j
  have hBmem (i : α) : B i ∈ C :=
    hC.sdiff_mem (hC.inter_mem (hV i) (intervalAlgebra_self I))
      (hC.biUnion_mem _ fun j _ => hV j)
  have hBsub (i : α) : B i ⊆ I := fun _ ht => ht.1.2
  have hBdisj : Pairwise (Disjoint on B) := by
    intro i j hij
    apply disjoint_left.mpr
    intro t hti htj
    exact hti.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, htj.1.1⟩)
  refine ⟨B, hBmem, hBsub, hBdisj, fun i => (measureReal_mono ?_).trans hD⟩
  intro t ht
  by_contra h
  have he (j : α) : t ∈ A j ↔ t ∈ V j := by
    have hn : t ∉ A j ∆ V j := fun hj => h (mem_iUnion.mpr ⟨j,hj⟩)
    simp only [mem_symmDiff] at hn
    tauto
  have hei : t ∈ A i ↔ t ∈ B i := by
    constructor
    · intro hai
      refine ⟨⟨(he i).mp hai, hi i hai⟩, ?_⟩
      intro hu
      obtain ⟨j, hj, hvj⟩ := mem_iUnion₂.mp hu
      exact disjoint_left.mp (hd (Finset.mem_erase.mp hj).1) ((he j).mpr hvj) hai
    · exact fun ht => (he i).mpr ht.1.1
  simp only [mem_symmDiff] at ht
  tauto

/-- A finite family of pairwise disjoint sets contained in the window,
with all members belonging to the countable interval algebra. -/
def IntervalPartition (I : Set ℝ) :=
  {p : Σ n : ℕ, Fin n → ↥(intervalAlgebra I) //
    (∀ i, (p.2 i).val ⊆ I) ∧ Pairwise (Disjoint on fun i => (p.2 i).val)}

instance (I : Set ℝ) : Countable (IntervalPartition I) := by
  letI : Countable ↥(intervalAlgebra I) := intervalAlgebra_countable I
  unfold IntervalPartition
  infer_instance

instance (I : Set ℝ) : Nonempty (IntervalPartition I) :=
  ⟨⟨⟨0, Fin.elim0⟩, (fun i => i.elim0), (fun i => i.elim0)⟩⟩

namespace Resolution
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T) [DecidableEq ι]

noncomputable def partitionEntrySum {I : Set ℝ} (hI : MeasurableSet I) (x y : ι)
    (p : IntervalPartition I) : ℝ :=
  ∑ i : Fin p.val.1, ‖S.proj (p.val.2 i).val (intervalAlgebra_measurable hI (p.val.2 i).property)
    (delta y) x‖

theorem partitionEntrySum_le_envelope {I : Set ℝ} (hI : MeasurableSet I) (x y : ι)
    (p : IntervalPartition I) : S.partitionEntrySum hI x y p ≤ S.envelope I x y :=
  S.align y x (fun i => (p.val.2 i).val)
    (fun i => intervalAlgebra_measurable hI (p.val.2 i).property) p.property.1 p.property.2

theorem envelope_eq_partition_iSup {I : Set ℝ} (hI : MeasurableSet I) (x y : ι) :
    S.envelope I x y = ⨆ p : IntervalPartition I, S.partitionEntrySum hI x y p := by
  classical
  let M := ⨆ p : IntervalPartition I, S.partitionEntrySum hI x y p
  have hB : BddAbove (range (S.partitionEntrySum hI x y)) :=
    ⟨_, forall_mem_range.mpr fun p => S.partitionEntrySum_le_envelope hI x y p⟩
  apply le_antisymm _ (ciSup_le fun p => S.partitionEntrySum_le_envelope hI x y p)
  apply S.envelope_le_of_partition_bound hI x y
  intro α _ A ha hi hd
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / (Fintype.card α + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  letI := S.finite (delta y)
  obtain ⟨B, hBmem, hBsub, hBdisj, hBerr⟩ :=
    approximate_interval_partition (S.mass (delta y)) hI A ha hi hd (δ := η^2) (by positivity)
  have hb (i : α) : MeasurableSet (B i) := intervalAlgebra_measurable hI (hBmem i)
  let e := Fintype.equivFin α
  let P : IntervalPartition I := ⟨⟨Fintype.card α, fun i => ⟨B (e.symm i), hBmem _⟩⟩,
    fun i => hBsub _, fun i j hij => hBdisj (e.symm.injective.ne hij)⟩
  have hsum : ∑ i, ‖S.proj (B i) (hb i) (delta y) x‖ ≤ M := by
    have he : (∑ i, ‖S.proj (B i) (hb i) (delta y) x‖) = S.partitionEntrySum hI x y P := by
      unfold partitionEntrySum
      exact Fintype.sum_equiv e _ _ fun i => by simp [P]
    rw [he]
    exact le_ciSup hB P
  calc
    _ ≤ ∑ i, (‖S.proj (B i) (hb i) (delta y) x‖ + η) := by
      apply Finset.sum_le_sum
      intro i _
      refine (S.proj_entry_norm_le_add (A i) (B i) (ha i) (hb i) x y).trans ?_
      refine add_le_add le_rfl ?_
      rw [← Real.sqrt_sq hη.le]
      exact Real.sqrt_le_sqrt (hBerr i)
    _ = (∑ i, ‖S.proj (B i) (hb i) (delta y) x‖) + (Fintype.card α:ℝ)*η := by simp [Finset.sum_add_distrib]
    _ ≤ M + ε := by
      apply add_le_add hsum
      dsimp [η]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card α + 1)]
      nlinarith

end Resolution

theorem measurable_lattice_envelope {d : ℕ} (X : Calculus) (hX : SpectralSupport X)
    {I : Set ℝ} (hI : MeasurableSet I) (x y : Site d) :
    Measurable fun ω : Config d => (latticeResolution X ω).envelope I x y := by
  simp only [Resolution.envelope_eq_partition_iSup _ hI]
  apply Measurable.iSup
  intro p
  unfold Resolution.partitionEntrySum
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_lattice_proj_entry X hX _ _ x y).norm

theorem integral_lattice_envelope {d : ℕ} {p : unitInterval} (X : Calculus)
    (hX : SpectralSupport X) {I : Set ℝ} (hI : MeasurableSet I) (hd : 0 < d)
    (R : Config d → Site d → ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hMoment : uniformMoment (bondLaw d p) R c)
    (hpoint : ∀ᵐ ω ∂bondLaw d p, ∀ x y,
      (latticeResolution X ω).envelope I x y ≤
        Real.exp (-γ * max ((latticeDist x y : ℝ) - R ω x) 0)) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ x y : Site d,
      Integrable (fun ω => (latticeResolution X ω).envelope I x y) (bondLaw d p) ∧
      (∫ ω, (latticeResolution X ω).envelope I x y ∂bondLaw d p) ≤
        K * Real.exp (-k * (latticeDist x y : ℝ)^stretch d) :=
  integral_lattice_envelope_le X I hd R hc hγ hMoment (measurable_lattice_envelope X hX hI) hpoint

end QuantumPercolation
