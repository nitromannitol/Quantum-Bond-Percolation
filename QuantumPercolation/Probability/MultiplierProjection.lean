import QuantumPercolation.Probability.MultiplierPolynomial

/-! Measurability of every Borel spectral projection entry. -/

namespace QuantumPercolation

open MeasureTheory Set Filter LatticeProb
open scoped Function InnerProductSpace

namespace Resolution
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)

theorem proj_empty_apply (u : Waves ι) : S.proj ∅ MeasurableSet.empty u = 0 := by
  have h := S.mass_proj u ∅ MeasurableSet.empty
  rw [measureReal_def, measure_empty, ENNReal.toReal_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at h
  exact h

theorem proj_compl (A : Set ℝ) (hA : MeasurableSet A) :
    S.proj Aᶜ hA.compl = S.proj univ MeasurableSet.univ - S.proj A hA := by
  have he : (fun t => (univ : Set ℝ).indicator (fun _ => (1:ℂ)) t -
      A.indicator (fun _ => (1:ℂ)) t) = Aᶜ.indicator (fun _ => (1:ℂ)) := by
    funext t
    by_cases ht : t ∈ A <;> simp [ht]
  rw [← S.indicator_apply_eq_proj Aᶜ hA.compl]
  rw [← S.apply_congr (bounded_sub (bounded_indicator_const univ MeasurableSet.univ 1)
    (bounded_indicator_const A hA 1)) (bounded_indicator_const Aᶜ hA.compl 1) he]
  rw [S.apply_sub _ _ (bounded_indicator_const univ MeasurableSet.univ 1)
    (bounded_indicator_const A hA 1), S.indicator_apply_eq_proj, S.indicator_apply_eq_proj]

theorem indicator_iUnion_finset {α : Type} (s : Finset α) (A : α → Set ℝ)
    (hd : Pairwise (Disjoint on A)) :
    (⋃ i ∈ s, A i).indicator (fun _ => (1:ℂ)) =
      fun t => ∑ i ∈ s, (A i).indicator (fun _ => (1:ℂ)) t := by
  classical
  funext t
  by_cases ht : t ∈ ⋃ i ∈ s, A i
  · obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp ht
    rw [indicator_of_mem ht, Finset.sum_eq_single_of_mem i hi, indicator_of_mem hti]
    intro j hj hji
    exact indicator_of_notMem (fun h => disjoint_left.mp (hd hji) h hti) _
  · rw [indicator_of_notMem ht, Finset.sum_eq_zero]
    intro i hi
    exact indicator_of_notMem (fun h => ht (mem_iUnion₂.mpr ⟨i, hi, h⟩)) _

theorem proj_iUnion_finset {α : Type} (s : Finset α) (A : α → Set ℝ)
    (ha : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    S.proj (⋃ i ∈ s, A i) (s.measurableSet_biUnion fun i _ => ha i) =
      ∑ i ∈ s, S.proj (A i) (ha i) := by
  classical
  let U := ⋃ i ∈ s, A i
  have hU : MeasurableSet U := s.measurableSet_biUnion fun i _ => ha i
  have he : U.indicator (fun _ => (1:ℂ)) =
      fun t => ∑ i : s, (A i).indicator (fun _ => (1:ℂ)) t := by
    rw [indicator_iUnion_finset s A hd]
    funext t
    exact (Finset.sum_coe_sort s (fun i => (A i).indicator (fun _ => (1:ℂ)) t)).symm
  rw [← S.indicator_apply_eq_proj U hU]
  rw [S.apply_congr (bounded_indicator_const U hU 1)
    (he ▸ bounded_indicator_const U hU 1) he]
  rw [S.simple s (fun i => A i) (fun i => ha i) (fun _ => 1)]
  simp only [one_smul]
  exact Finset.sum_coe_sort s (fun i => S.proj (A i) (ha i))

theorem tendsto_proj_iUnion (A : ℕ → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (u : Waves ι) (x : ι) :
    Tendsto (fun n => S.proj (⋃ i ∈ Finset.range n, A i)
      ((Finset.range n).measurableSet_biUnion fun i _ => ha i) u x) atTop
      (nhds (S.proj (⋃ i, A i) (MeasurableSet.iUnion ha) u x)) := by
  let F (n : ℕ) := (⋃ i ∈ Finset.range n, A i).indicator (fun _ => (1:ℂ))
  let f := (⋃ i, A i).indicator (fun _ => (1:ℂ))
  have hF (n : ℕ) : BorelBounded (F n) :=
    bounded_indicator_const _ ((Finset.range n).measurableSet_biUnion fun i _ => ha i) 1
  have hf : BorelBounded f := bounded_indicator_const _ (MeasurableSet.iUnion ha) 1
  have hb : ∀ᵐ t ∂S.mass u, ∀ n, ‖F n t - f t‖ ≤ 2 := by
    apply ae_of_all
    intro t n
    apply (norm_sub_le _ _).trans
    have h₁ : ‖F n t‖ ≤ 1 := by
      by_cases ht : t ∈ ⋃ i ∈ Finset.range n, A i
      · simp only [F, indicator_of_mem ht, norm_one, le_refl]
      · simp only [F, indicator_of_notMem ht, norm_zero]; norm_num
    have h₂ : ‖f t‖ ≤ 1 := by
      by_cases ht : t ∈ ⋃ i, A i <;> simp [f, ht]
    linarith
  have hl : ∀ᵐ t ∂S.mass u, Tendsto (fun n => F n t) atTop (nhds (f t)) := by
    apply ae_of_all
    intro t
    by_cases ht : t ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ht
      rw [show f t = 1 by simp [f, ht]]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (i+1)] with n hn
      have hn' : t ∈ ⋃ j ∈ Finset.range n, A j :=
        mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), hi⟩
      exact (indicator_of_mem hn' (fun _ => (1:ℂ))).symm
    · rw [show f t = 0 by simp [f, ht]]
      have he (n : ℕ) : F n t = 0 := by
        apply indicator_of_notMem
        intro h
        obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
        exact ht (mem_iUnion.mpr ⟨i,hi⟩)
      simpa only [he] using tendsto_const_nhds (x := (0:ℂ)) (f := atTop)
  have h := S.tendsto_apply_entry hf hF u x (by norm_num : 0 ≤ (2:ℝ)) hb hl
  have heF : (fun n => S.apply (F n) (hF n) u x) =
      fun n => S.proj (⋃ i ∈ Finset.range n, A i)
        ((Finset.range n).measurableSet_biUnion fun i _ => ha i) u x := by
    funext n
    exact congrArg (fun L : Waves ι →L[ℂ] Waves ι => L u x)
      (S.indicator_apply_eq_proj _ ((Finset.range n).measurableSet_biUnion fun i _ => ha i))
  have hef : S.apply f hf u x = S.proj (⋃ i, A i) (MeasurableSet.iUnion ha) u x :=
    congrArg (fun L : Waves ι →L[ℂ] Waves ι => L u x)
      (S.indicator_apply_eq_proj _ (MeasurableSet.iUnion ha))
  rwa [heF, hef] at h

end Resolution

theorem measurable_lattice_proj_entry {d : ℕ} (X : Calculus) (hX : SpectralSupport X)
    (A : Set ℝ) (hA : MeasurableSet A) (x y : Site d) :
    Measurable fun ω : Config d => (latticeResolution X ω).proj A hA (delta y) x := by
  apply MeasurableSpace.induction_on_inter
    (C := fun A hA => Measurable fun ω : Config d => (latticeResolution X ω).proj A hA (delta y) x)
    Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_ ?_ ?_ A hA
  · simpa only [Resolution.proj_empty_apply, lp.coeFn_zero, Pi.zero_apply] using (measurable_const :
      Measurable fun _ : Config d => (0:ℂ))
  · intro A hA
    obtain ⟨a, ha⟩ := mem_iUnion.mp hA
    obtain rfl := mem_singleton_iff.mp ha
    exact measurable_halfLine_proj_entry X hX a x y
  · intro A hA ih
    have h (ω : Config d) : (latticeResolution X ω).proj univ MeasurableSet.univ = 1 := by
      apply Resolution.proj_eq_id_of_support
      · exact hX.mass_univ (H ω) (H_selfAdjoint ω)
      · simp
    convert (measurable_const : Measurable (fun _ : Config d => delta y x)).sub ih using 1
    funext ω
    rw [Resolution.proj_compl, h]
    rfl
  · intro A hd ha ih
    apply measurable_of_tendsto_metrizable (f := fun n ω => (latticeResolution X ω).proj
      (⋃ i ∈ Finset.range n, A i) ((Finset.range n).measurableSet_biUnion fun i _ => ha i) (delta y) x)
    · intro n
      simp only [Resolution.proj_iUnion_finset _ _ A ha hd, _root_.sum_apply,
        lp.coeFn_sum, Finset.sum_apply]
      exact Finset.measurable_fun_sum _ fun i _ => ih i
    · exact tendsto_pi_nhds.mpr fun ω => (latticeResolution X ω).tendsto_proj_iUnion A ha (delta y) x

end QuantumPercolation
