import QuantumPercolation.CellBoxes
import QuantumPercolation.Finite.LatticeIncidence
import QuantumPercolation.Probability.BernoulliMoment
import QuantumPercolation.Probability.BernoulliInitial

/-! Instantiate the annealed walk bound on the concrete odd lattice box. -/

open MeasureTheory
open scoped BigOperators

namespace QuantumPercolation

variable {d : ℕ}

/-- The unique direction from an odd column to a retained even row,
when the row is a neighbor of that particular column. -/
noncomputable def finiteStarDirection (Q : Finset (OddSite d)) (y : Finite.evenNeighbors Q)
    (x : Q) : Option (StarDirection d) := by
  classical
  exact if h : ∃ k, Finite.starNeighbor x.val k = y.val then some h.choose else none

theorem starIncidence_eq_finite (Q : Finset (OddSite d)) (b : Finite.StarPatterns d) :
    starIncidence (Function.Embedding.subtype (· ∈ Q)) (finiteStarDirection Q) b =
      Finite.starIncidence Q b := by
  classical
  ext y x
  rw [Finite.starIncidence_apply]
  by_cases h : ∃ k, Finite.starNeighbor x.val k = y.val
  · have hk := h.choose_spec
    rw [Finset.sum_eq_single_of_mem h.choose (Finset.mem_univ _)]
    · simp [starIncidence, finiteStarDirection, h, hk]
    · intro j _ hj
      have hne : Finite.starNeighbor x.val j ≠ y.val := fun he =>
        hj (Finite.starNeighbor_injective x.val (he.trans hk.symm))
      simp [hne]
  · have hnone (k : StarDirection d) : Finite.starNeighbor x.val k ≠ y.val := fun hk => h ⟨k, hk⟩
    simp [starIncidence, finiteStarDirection, hnone]

theorem fullStarIncidence_eq_finite (Q : Finset (OddSite d)) :
    fullStarIncidence (finiteStarDirection Q) = Finite.starIncidence Q (fun _ _ => true) := by
  rw [← starIncidence_eq_finite]
  ext y x
  cases h : finiteStarDirection Q y x <;> simp [fullStarIncidence, starIncidence, h]

/-- The walk estimate of Section 4.1 in the cell metric of the paper, for the concrete
finite-box Gram matrix and the conditioned star shape law. -/
theorem integral_finite_starGram_pow_le (hd : 0 < d) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (Q : Finset (OddSite d))
    (n : ℕ) (x y : Q) :
    (∫ b, (Finite.gram (Finite.starIncidence Q b) ^ (n + 1)) x y
      ∂Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p)) ≤
      ((2 * (d : ℝ)) ^ 2) ^ (n + 1) * ((p : ℝ) / (starActivation d p : ℝ)) ^
        cellDist ((cellEquiv d).symm x.val) ((cellEquiv d).symm y.val) := by
  classical
  let dist (x y : Q) := cellDist ((cellEquiv d).symm x.val) ((cellEquiv d).symm y.val)
  let B := Finite.starIncidence Q (fun _ _ => true)
  have hrange (i : Finite.evenNeighbors Q) (x y : Q)
      (hx : fullStarIncidence (finiteStarDirection Q) i x = 1)
      (hy : fullStarIncidence (finiteStarDirection Q) i y = 1) : dist x y ≤ 1 := by
    apply Finite.cellDist_le_one_of_starGram_ne_zero Q (fun _ _ => true)
    have hx' : B i x = 1 := by rwa [fullStarIncidence_eq_finite] at hx
    have hy' : B i y = 1 := by rwa [fullStarIncidence_eq_finite] at hy
    have h := Finset.single_le_sum (f := fun j => B j x * B j y)
      (fun j _ => mul_nonneg (Finite.starIncidence_nonneg Q _ j x)
        (Finite.starIncidence_nonneg Q _ j y)) (Finset.mem_univ i)
    rw [hx', hy', one_mul] at h
    rw [Finite.gram_apply]
    exact ne_of_gt (zero_lt_one.trans_le h)
  have hrow (x : Q) :
      ∑ y, ((fullStarIncidence (finiteStarDirection Q)).transpose *
        fullStarIncidence (finiteStarDirection Q)) x y ≤ (2 * (d : ℝ)) ^ 2 := by
    rw [fullStarIncidence_eq_finite]
    exact Finite.starGram_row_sum_le Q _ x
  have h := integral_starGram_pow_le hd hp₀ hp₁ (Function.Embedding.subtype (· ∈ Q))
    (finiteStarDirection Q) dist (fun _ => cellDist_self _) (fun _ _ => cellDist_comm _ _)
    (fun _ _ _ => cellDist_triangle _ _ _) hrange (sq_nonneg _) hrow n x y
  simp only [starIncidence_eq_finite] at h
  exact h

private theorem measurable_starGram_pow (Q : Finset (OddSite d)) (n : ℕ) (x y : Q) :
    Measurable (fun b : Finite.StarPatterns d => (Finite.gram (Finite.starIncidence Q b) ^ n) x y) := by
  have hm (i : Finite.evenNeighbors Q) (j : Q) : Measurable (fun b : Finite.StarPatterns d =>
      Finite.starIncidence Q b i j) := by
    simpa only [starIncidence_eq_finite] using
      measurable_starIncidence (Function.Embedding.subtype (· ∈ Q)) (finiteStarDirection Q) i j
  have hK (x y : Q) : Measurable (fun b : Finite.StarPatterns d =>
      Finite.gram (Finite.starIncidence Q b) x y) := by
    simp only [Finite.gram_apply]
    exact Finset.measurable_sum _ fun i _ => (hm i x).mul (hm i y)
  induction n generalizing x with
  | zero => simp only [pow_zero]; exact measurable_const
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]
    exact Finset.measurable_sum _ fun j _ => (hK x j).mul (ih j)

private theorem starGram_pow_nonneg (Q : Finset (OddSite d)) (b : Finite.StarPatterns d)
    (n : ℕ) (x y : Q) : 0 ≤ (Finite.gram (Finite.starIncidence Q b) ^ n) x y := by
  induction n generalizing x with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ (ih j)
    rw [Finite.gram_apply]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (Finite.starIncidence_nonneg Q b i x) (Finite.starIncidence_nonneg Q b i j)

/-- The all-activated nonnegative Neumann series on a concrete odd box. -/
noncomputable def initialStarSeries (Q : Finset (OddSite d)) (t₀ : ℝ)
    (b : Finite.StarPatterns d) (x y : Q) : ℝ :=
  ∑' n, (Finite.gram (Finite.starIncidence Q b) ^ n) x y / t₀ ^ (n + 1)

/-- The base probability bound of Section 4.1 for the dominating series on a concrete
box, once the deterministic norm deficit is available. -/
theorem prob_initialStarSeries_le (hd : 0 < d) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (Q : Finset (OddSite d))
    {gap t₀ m cutoff : ℝ} (hgap : 0 ≤ gap) (hm : 0 ≤ m)
    (hlog : 4 * m ≤ -Real.log ((p : ℝ) / (starActivation d p : ℝ)))
    (hbase : 0 ≤ (2 * (d : ℝ)) ^ 2 - gap) (ht : (2 * (d : ℝ)) ^ 2 - gap / 2 < t₀)
    (hnorm : ∀ b n (x y : Q),
      (Finite.gram (Finite.starIncidence Q b) ^ n) x y ≤ ((2 * (d : ℝ)) ^ 2 - gap) ^ n) :
    (Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p)).real
      {b | ∃ x y : Q, Real.exp (cutoff -
        m * (cellDist ((cellEquiv d).symm x.val) ((cellEquiv d).symm y.val) : ℝ)) ≤
          initialStarSeries Q t₀ b x y} ≤
      (Q.card : ℝ) ^ 2 * (t₀ - ((2 * (d : ℝ)) ^ 2 - gap / 2))⁻¹ * Real.exp (-cutoff) := by
  letI := starShapeLaw_isProbabilityMeasure hd hp₀
  let P := Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p)
  let Γ := (2 * (d : ℝ)) ^ 2
  let σ := (p : ℝ) / (starActivation d p : ℝ)
  let dist (x y : Q) := cellDist ((cellEquiv d).symm x.val) ((cellEquiv d).symm y.val)
  let f (x y : Q) (n : ℕ) (b : Finite.StarPatterns d) := (Finite.gram (Finite.starIncidence Q b) ^ n) x y
  have hΓ : 0 ≤ Γ := by positivity
  have hΓ' : 0 ≤ Γ - gap / 2 := by linarith only [hbase, hΓ]
  have ht₀ : 0 < t₀ := hΓ'.trans_lt ht
  have hfint (x y : Q) (n : ℕ) : Integrable (f x y n) P := by
    refine (integrable_const ((Γ - gap) ^ n)).mono' (measurable_starGram_pow Q n x y).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun b => by
      rw [Real.norm_of_nonneg (starGram_pow_nonneg Q b n x y)]
      exact hnorm b n x y
  have hmean (x y : Q) (n : ℕ) :
      (∫ b, f x y n b ∂P) ≤ Real.exp (-2 * m * (dist x y : ℝ)) * (Γ - gap / 2) ^ n := by
    have hK := integral_mono (hfint x y n) (integrable_const ((Γ - gap) ^ n)) (fun b => hnorm b n x y)
    rw [integral_const, probReal_univ, one_smul] at hK
    have hwalk : (∫ b, f x y n b ∂P) ≤ Γ ^ n * σ ^ dist x y := by
      cases n with
      | zero =>
        simp only [f, pow_zero, Matrix.one_apply, one_mul]
        by_cases h : x = y
        · subst y
          simp [dist, integral_const, probReal_univ]
        · simp only [if_neg h, integral_zero]
          exact pow_nonneg (div_nonneg hp₀.le (starActivation_pos hd hp₀).le) _
      | succ n => exact integral_finite_starGram_pow_le hd hp₀ hp₁ Q n x y
    exact expected_power_geometric_mean (integral_nonneg (fun b => starGram_pow_nonneg Q b n x y))
      hbase hΓ (div_pos hp₀ (starActivation_pos hd hp₀)) hlog n (dist x y) hwalk hK
  have hseries (x y : Q) (b : Finite.StarPatterns d) : 0 ≤ initialStarSeries Q t₀ b x y :=
    tsum_nonneg fun n => div_nonneg (starGram_pow_nonneg Q b n x y) (pow_nonneg ht₀.le _)
  have hseries_int (x y : Q) : Integrable (fun b => initialStarSeries Q t₀ b x y) P := by
    let D := ∑' n, (Γ - gap) ^ n / t₀ ^ (n + 1)
    have hD : Summable (fun n => (Γ - gap) ^ n / t₀ ^ (n + 1)) := by
      have hlt : Γ - gap < t₀ := by linarith only [ht, hgap]
      have hgeom := (hasSum_geometric_of_lt_one (div_nonneg hbase ht₀.le)
        ((div_lt_one ht₀).2 hlt)).summable.mul_left t₀⁻¹
      have heq (n : ℕ) : (Γ - gap) ^ n / t₀ ^ (n + 1) =
          t₀⁻¹ * ((Γ - gap) / t₀) ^ n := by
        rw [div_pow, pow_succ]
        field_simp
      simpa only [heq] using hgeom
    have hbound (b) (n : ℕ) : f x y n b / t₀ ^ (n + 1) ≤ (Γ - gap) ^ n / t₀ ^ (n + 1) :=
      div_le_div_of_nonneg_right (hnorm b n x y) (pow_nonneg ht₀.le _)
    refine (integrable_const D).mono' ?_ (Filter.Eventually.of_forall fun b => ?_)
    · exact (Measurable.tsum fun n => (measurable_starGram_pow Q n x y).div_const _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hseries x y b)]
      exact (Summable.of_nonneg_of_le
        (fun n => div_nonneg (starGram_pow_nonneg Q b n x y) (pow_nonneg ht₀.le _))
        (hbound b) hD).tsum_le_tsum (hbound b) hD
  have he (x y : Q) : (∫ b, initialStarSeries Q t₀ b x y ∂P) ≤
      (t₀ - (Γ - gap / 2))⁻¹ * Real.exp (-2 * m * (dist x y : ℝ)) := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact integral_neumann_entries_le (f x y) hΓ' ht (hfint x y)
      (fun n b => starGram_pow_nonneg Q b n x y) (hmean x y)
  simpa only [Fintype.card_coe] using
    prob_initial_entry_failure_le (μ := P) (fun x y b => initialStarSeries Q t₀ b x y)
      (fun x y => (dist x y : ℝ)) (inv_nonneg.mpr (sub_nonneg.mpr ht.le)) hm
      (fun _ _ => Nat.cast_nonneg _) hseries_int (fun x y => Filter.Eventually.of_forall (hseries x y)) he

end QuantumPercolation
