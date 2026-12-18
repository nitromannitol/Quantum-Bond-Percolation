import QuantumPercolation.Probability.BernoulliWalk
import QuantumPercolation.Probability.CountingWalks

/-! The expected matrix-power bound of Section 4.1 for the conditioned shape law. -/

open MeasureTheory
open scoped BigOperators

namespace QuantumPercolation

open FiniteLaw

variable {d : ℕ} {e o : Type*}

/-- Read the shape entry of a finite box incidence, given the direction of
each possible even-to-odd bond. The row type may include exterior neighbors. -/
def starIncidence (odd : o ↪ OddSite d) (direction : e → o → Option (StarDirection d))
    (b : OddSite d → Star d) : Matrix e o ℝ :=
  fun i j => match direction i j with
    | none => 0
    | some k => if b (odd j) k then 1 else 0

/-- The all-open incidence used to count the possible walks. -/
def fullStarIncidence (direction : e → o → Option (StarDirection d)) : Matrix e o ℝ :=
  fun i j => if (direction i j).isSome then 1 else 0

private theorem starIncidence_binary (odd : o ↪ OddSite d)
    (direction : e → o → Option (StarDirection d)) (b : OddSite d → Star d) (i : e) (j : o) :
    starIncidence odd direction b i j = 0 ∨ starIncidence odd direction b i j = 1 := by
  unfold starIncidence
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem fullStarIncidence_binary (direction : e → o → Option (StarDirection d))
    (i : e) (j : o) : fullStarIncidence direction i j = 0 ∨ fullStarIncidence direction i j = 1 := by
  unfold fullStarIncidence
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem starIncidence_eq_one {odd : o ↪ OddSite d}
    {direction : e → o → Option (StarDirection d)} {b : OddSite d → Star d} {i : e} {j : o}
    (h : starIncidence odd direction b i j = 1) :
    ∃ k, direction i j = some k ∧ b (odd j) k = true := by
  unfold starIncidence at h
  split at h
  · norm_num at h
  · rename_i k hk
    exact ⟨k, hk, by simpa using h⟩

theorem measurable_starIncidence (odd : o ↪ OddSite d)
    (direction : e → o → Option (StarDirection d)) (i : e) (j : o) :
    Measurable (fun b => starIncidence odd direction b i j) := by
  unfold starIncidence
  split
  · exact measurable_const
  · exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const measurable_const

private def rangeOneGraph (δ : o → o → ℕ) (hsym : ∀ x y, δ x y = δ y x) : SimpleGraph o where
  Adj x y := x ≠ y ∧ δ x y ≤ 1
  symm := ⟨fun x y h => ⟨h.1.symm, hsym x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [DecidableEq e] [DecidableEq o]

private theorem alternatingWalk_exists (direction : e → o → Option (StarDirection d))
    (δ : o → o → ℕ) (hsym : ∀ x y, δ x y = δ y x)
    (hrange : ∀ i x y, fullStarIncidence direction i x = 1 →
      fullStarIncidence direction i y = 1 → δ x y ≤ 1)
    (n : ℕ) (x : o) (w : Word (e × o) n)
    (hfull : ∀ ij ∈ alternatingEdges n x w, fullStarIncidence direction ij.1 ij.2 = 1) :
    ∃ path : (rangeOneGraph δ hsym).Walk x (alternatingEnd n x w),
      path.support ⊆ alternatingSites n x w := by
  induction n generalizing x with
  | zero => exact ⟨.nil, fun _ h => h⟩
  | succ n ih =>
    rcases w with ⟨w, i, j⟩
    have hx := hfull (i, x) (Finset.mem_insert_self _ _)
    have hj := hfull (i, j) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨path, hpath⟩ := ih j w (fun ij hij =>
      hfull ij (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hij)))
    change ∃ path : (rangeOneGraph δ hsym).Walk x (alternatingEnd n j w),
      path.support ⊆ x :: alternatingSites n j w
    by_cases h : x = j
    · subst j
      exact ⟨path, fun z hz => List.mem_cons_of_mem _ (hpath hz)⟩
    · have hadj : (rangeOneGraph δ hsym).Adj x j := ⟨h, hrange i x j hx hj⟩
      refine ⟨.cons hadj path, ?_⟩
      intro z hz
      simpa only [SimpleGraph.Walk.support_cons, List.mem_cons] using
        (show z = x ∨ z ∈ alternatingSites n j w from (List.mem_cons.mp hz).imp_right (fun h => hpath h))

private theorem fullGram_pow_row_le [Fintype o] (K : Matrix o o ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y ≤ Γ) (n : ℕ) :
    (∀ x y, 0 ≤ (K ^ n) x y) ∧ ∀ x, ∑ y, (K ^ n) x y ≤ Γ ^ n := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    exact ⟨fun x y => by split <;> norm_num, fun x => by simp⟩
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]
    refine ⟨fun x y => Finset.sum_nonneg fun j _ => mul_nonneg (hK x j) (ih.1 j y), ?_⟩
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, K x j * Γ ^ n := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih.2 j) (hK x j)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow x) (pow_nonneg hΓ n)

/-- Annealed odd Gram walk estimate. The deterministic hypotheses express
range one in the chosen distance and the full-pattern row-sum bound. -/
theorem integral_starGram_pow_le [Fintype e] [Fintype o]
    (hd : 0 < d) {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (odd : o ↪ OddSite d) (direction : e → o → Option (StarDirection d))
    (δ : o → o → ℕ) (hdiag : ∀ x, δ x x = 0) (hsym : ∀ x y, δ x y = δ y x)
    (htriangle : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hrange : ∀ i x y, fullStarIncidence direction i x = 1 →
      fullStarIncidence direction i y = 1 → δ x y ≤ 1)
    {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hrow : ∀ x, ∑ y, ((fullStarIncidence direction).transpose * fullStarIncidence direction) x y ≤ Γ)
    (n : ℕ) (x y : o) :
    ∫ b, (((starIncidence odd direction b).transpose * starIncidence odd direction b) ^ (n + 1)) x y
      ∂Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p) ≤
      Γ ^ (n + 1) * ((p : ℝ) / (starActivation d p : ℝ)) ^ δ x y := by
  classical
  letI := starShapeLaw_isProbabilityMeasure hd hp₀
  let μ := Measure.infinitePi (fun _ : OddSite d => starShapeLaw d p)
  let B := fullStarIncidence direction
  let σ := (p : ℝ) / (starActivation d p : ℝ)
  have hσ : 0 ≤ σ := div_nonneg hp₀.le (starActivation_pos hd hp₀).le
  let event (w : Word (e × o) (n + 1)) : Set (OddSite d → Star d) :=
    ⋂ ij : alternatingEdges (n + 1) x w, {b | starIncidence odd direction b ij.1.1 ij.1.2 = 1}
  have hmeas (w) : MeasurableSet (event w) :=
    MeasurableSet.iInter fun ij => measurableSet_eq_fun
      (measurable_starIncidence odd direction ij.1.1 ij.1.2) measurable_const
  have hstep (w : Word (e × o) (n + 1)) (b : OddSite d → Star d) :
      alternatingWeight (starIncidence odd direction b) (n + 1) x y w =
        if alternatingEnd (n + 1) x w = y then (event w).indicator (fun _ => (1 : ℝ)) b else 0 := by
    rw [alternatingWeight_binary _ (starIncidence_binary odd direction b)]
    simp only [event, Set.indicator, Set.mem_iInter, Set.mem_setOf_eq, Subtype.forall]
    split <;> simp_all
  have hrel :
      (fun b => (((starIncidence odd direction b).transpose * starIncidence odd direction b)
        ^ (n + 1)) x y) =
      fun b => ∑ w, if alternatingEnd (n + 1) x w = y then
        (event w).indicator (fun _ => (1 : ℝ)) b else 0 := by
    funext b
    rw [pow_transpose_mul_apply_eq_sum]
    exact Finset.sum_congr rfl (fun w _ => hstep w b)
  change (∫ b, (((starIncidence odd direction b).transpose * starIncidence odd direction b)
    ^ (n + 1)) x y ∂μ) ≤ Γ ^ (n + 1) * σ ^ δ x y
  rw [hrel]
  rw [integral_finsetSum]
  · have hterm (w : Word (e × o) (n + 1)) :
        (∫ b, if alternatingEnd (n + 1) x w = y then
          (event w).indicator (fun _ => (1 : ℝ)) b else 0 ∂μ) ≤
          alternatingWeight B (n + 1) x y w * σ ^ δ x y := by
      rw [alternatingWeight_binary _ (fullStarIncidence_binary direction)]
      by_cases hend : alternatingEnd (n + 1) x w = y
      · simp only [hend, if_true, true_and]
        rw [show (fun _ : OddSite d → Star d => (1 : ℝ)) = 1 from rfl,
          integral_indicator_one (μ := μ) (hmeas w)]
        by_cases hfull : ∀ ij ∈ alternatingEdges (n + 1) x w, B ij.1 ij.2 = 1
        · rw [if_pos hfull, one_mul]
          obtain ⟨path, hp⟩ := alternatingWalk_exists direction δ hsym hrange _ x w hfull
          let sites := (alternatingSites (n + 1) x w).toFinset
          have hdist : δ x y ≤ sites.card := by
            rw [← hend]
            refine (walk_dist_le_card_support (G := rangeOneGraph δ hsym)
              δ hdiag htriangle (fun h => h.2) path).trans ?_
            exact Finset.card_le_card fun a ha => List.mem_toFinset.mpr (hp (List.mem_toFinset.mp ha))
          by_cases he : (event w).Nonempty
          · obtain ⟨b, hb⟩ := he
            have hwitness (v : o) (hv : v ∈ sites) :
                ∃ i k, (i, v) ∈ alternatingEdges (n + 1) x w ∧ direction i v = some k := by
              obtain ⟨i, hi⟩ := alternatingSites_has_edge n x w v (List.mem_toFinset.mp hv)
              have hopen := Set.mem_iInter.mp hb ⟨(i, v), hi⟩
              obtain ⟨k, hk, _⟩ := starIncidence_eq_one hopen
              exact ⟨i, k, hi, hk⟩
            have hex (v : OddSite d) (hv : v ∈ sites.map odd) :
                ∃ k, ∀ b ∈ event w, b v k = true := by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
              obtain ⟨i, k, hi, hk⟩ := hwitness a ha
              refine ⟨k, fun b hb => ?_⟩
              have hopen := Set.mem_iInter.mp hb ⟨(i, a), hi⟩
              simpa [starIncidence, hk] using hopen
            let dir (v : OddSite d) := if hv : v ∈ sites.map odd then (hex v hv).choose
              else (⟨0, hd⟩, false)
            exact starShape_walk_event_le hd hp₀ hp₁ (sites.map odd) dir _ (by simpa using hdist)
              (event w) (fun b hb v hv => by
                unfold dir
                rw [dif_pos hv]
                exact (hex v hv).choose_spec b hb)
          · rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty]
            exact pow_nonneg hσ _
        · rw [if_neg hfull, zero_mul]
          have hempty : event w = ∅ := by
            apply Set.not_nonempty_iff_eq_empty.mp
            rintro ⟨b, hb⟩
            apply hfull
            intro ij hij
            obtain ⟨k, hk, _⟩ := starIncidence_eq_one (Set.mem_iInter.mp hb ⟨ij, hij⟩)
            simp [B, fullStarIncidence, hk]
          simp [hempty]
      · simp [hend]
    calc
      _ ≤ ∑ w, alternatingWeight B (n + 1) x y w * σ ^ δ x y :=
        Finset.sum_le_sum fun w _ => hterm w
      _ = ((B.transpose * B) ^ (n + 1)) x y * σ ^ δ x y := by
        rw [← Finset.sum_mul, ← pow_transpose_mul_apply_eq_sum]
      _ ≤ _ := by
        have hnonneg (z w : o) : 0 ≤ (B.transpose * B) z w := by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (by simp [B, fullStarIncidence]; split <;> norm_num)
            (by simp [B, fullStarIncidence]; split <;> norm_num)
        obtain ⟨hpos, hbound⟩ := fullGram_pow_row_le (B.transpose * B) hΓ hnonneg hrow (n + 1)
        exact mul_le_mul_of_nonneg_right
          ((Finset.single_le_sum (fun j _ => hpos x j) (Finset.mem_univ y)).trans (hbound x))
          (pow_nonneg hσ _)
  · intro w _
    by_cases hend : alternatingEnd (n + 1) x w = y
    · simpa only [if_pos hend] using (integrable_const (1 : ℝ)).indicator (hmeas w)
    · simp [hend]

end QuantumPercolation
