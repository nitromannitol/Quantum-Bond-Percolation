import QuantumPercolation.SpectralResolution
import QuantumPercolation.SpectralAtoms

/-! Phase alignment and pure point spectral measures from a summable column. -/

namespace QuantumPercolation
open MeasureTheory Set
open scoped Function InnerProductSpace

variable {ι α : Type}

theorem waves_norm_le_tsum (u : Waves ι) (h : Summable (fun x => ‖u x‖)) :
    ‖u‖ ≤ ∑' x, ‖u x‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (tsum_nonneg fun x => norm_nonneg _)
  intro s
  norm_num
  refine (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (u i))).trans ?_
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    (h.sum_le_tsum s fun i _ => norm_nonneg _) _

namespace Resolution
variable {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T) [DecidableEq ι]
variable {I : Set ℝ} [Fintype α]

private theorem phase_choice (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨0, by simp [h]⟩
  exact ⟨(‖z‖ : ℂ) / z, by simp [norm_ne_zero_iff.mpr h], div_mul_cancel₀ _ h⟩

theorem align (x y : ι) (A : α → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hi : ∀ i, A i ⊆ I) (hd : Pairwise (Disjoint on A)) :
    ∑ i, ‖S.proj (A i) (ha i) (delta x) y‖ ≤ S.envelope I y x := by
  classical
  choose c hc he using fun i => phase_choice (S.proj (A i) (ha i) (delta x) y)
  let f := fun t => ∑ i, (A i).indicator (fun _ => c i) t
  have hf : Admissible I f := by
    refine ⟨Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (ha i)), ?_, ?_⟩
    · intro t
      by_cases h : ∃ i, t ∈ A i
      · obtain ⟨i, h⟩ := h
        unfold f
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), indicator_of_mem h]
        · exact hc i
        · intro j _ hj
          exact indicator_of_notMem (fun ht => disjoint_left.mp (hd hj) ht h) _
      · push Not at h
        simp [f, indicator_of_notMem, h]
    · intro t ht
      exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => ht (hi i h)) _
  have h := S.entry_le_envelope hf y x
  rw [S.simple α A ha c, ← inner_delta, _root_.sum_apply, inner_sum] at h
  simp only [_root_.smul_apply, inner_smul_right, inner_delta, he,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] at h
  exact h

theorem disjoint_sqrt_mass_le (x : ι) (hs : Summable (fun y => S.envelope I y x))
    (A : α → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hi : ∀ i, A i ⊆ I) (hd : Pairwise (Disjoint on A)) :
    ∑ i, Real.sqrt ((S.mass (delta x)).real (A i)) ≤ ∑' y, S.envelope I y x := by
  let u := fun i => S.proj (A i) (ha i) (delta x)
  have hsum (i : α) : Summable (fun y => ‖u i y‖) := by
    apply Summable.of_nonneg_of_le (fun y => norm_nonneg _) _ hs
    intro y
    refine le_trans ?_ (S.align x y A ha hi hd)
    exact Finset.single_le_sum (f := fun j => ‖u j y‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, ∑' y, ‖u i y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [S.mass_proj _ _ (ha i), Real.sqrt_sq (norm_nonneg _)]
      exact waves_norm_le_tsum _ (hsum i)
    _ = ∑' y, ∑ i, ‖u i y‖ := (Summable.tsum_finsetSum (fun i _ => hsum i)).symm
    _ ≤ _ := (summable_sum (fun i _ => hsum i)).tsum_le_tsum (fun y => S.align x y A ha hi hd) hs

theorem column_pure_point (x : ι) (hI : IsCompact I)
    (hs : Summable (fun y => S.envelope I y x)) :
    S.mass (delta x) (I \ atoms (S.mass (delta x))) = 0 := by
  letI := S.finite (delta x)
  exact diffuse_remainder_null _ hI (C := ∑' y, S.envelope I y x)
    (fun _ _ => S.disjoint_sqrt_mass_le x hs)

end Resolution
end QuantumPercolation
