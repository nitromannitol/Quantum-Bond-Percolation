import QuantumPercolation.Probability.MultiplierSupport
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Polynomial approximation of the spectral half-line projections. -/

namespace QuantumPercolation

open MeasureTheory Set Filter LatticeProb

noncomputable def clippedPolynomial (B : ℝ) (p : Polynomial ℝ) : ℝ → ℂ :=
  (Icc (-B) B).indicator (fun t => ((p.eval t : ℝ) : ℂ))

theorem clippedPolynomial_add (B : ℝ) (p q : Polynomial ℝ) :
    clippedPolynomial B (p+q) = fun t => clippedPolynomial B p t + clippedPolynomial B q t := by
  funext t
  by_cases ht : t ∈ Icc (-B) B <;> simp [clippedPolynomial, ht]

theorem clippedPolynomial_monomial (B c : ℝ) (n : ℕ) :
    clippedPolynomial B (Polynomial.monomial n c) = clippedMonomial B c n := by
  funext t
  by_cases ht : t ∈ Icc (-B) B <;> simp [clippedPolynomial, clippedMonomial, ht]

theorem bounded_clippedPolynomial {B : ℝ} (hB : 0 ≤ B) (p : Polynomial ℝ) :
    BorelBounded (clippedPolynomial B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [clippedPolynomial_add]
    obtain ⟨hp, Cp, hCp⟩ := hp
    obtain ⟨hq, Cq, hCq⟩ := hq
    exact ⟨hp.add hq, Cp+Cq, fun t => (norm_add_le _ _).trans (add_le_add (hCp _) (hCq _))⟩
  | monomial n c =>
    rw [clippedPolynomial_monomial]
    exact bounded_clippedMonomial hB c n

theorem measurable_clippedPolynomial_entry {d : ℕ} (X : Calculus) (hX : SpectralSupport X)
    (p : Polynomial ℝ) (x y : Site d) :
    Measurable fun ω : Config d => (latticeResolution X ω).apply
      (clippedPolynomial (4*d) p) (bounded_clippedPolynomial (by positivity) p) (delta y) x := by
  have hB : (0 : ℝ) ≤ 4*d := by positivity
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext ω
    let S := latticeResolution X ω
    have he := S.apply_congr (bounded_clippedPolynomial hB (p+q))
      (show BorelBounded (fun t => clippedPolynomial (4*d) p t + clippedPolynomial (4*d) q t) from
        clippedPolynomial_add (4*d) p q ▸ bounded_clippedPolynomial hB (p+q))
      (clippedPolynomial_add (4*d) p q)
    rw [he, S.add]
    rfl
  | monomial n c =>
    convert (measurable_const : Measurable (fun _ : Config d => (c : ℂ))).mul
      (measurable_H_power_entry n x y) using 1
    funext ω
    let S := latticeResolution X ω
    have he := S.apply_congr (bounded_clippedPolynomial hB (Polynomial.monomial n c))
      (bounded_clippedMonomial hB c n) (clippedPolynomial_monomial (4*d) c n)
    rw [he, S.clippedMonomial_apply hB
      (hX.mass_univ (H ω) (H_selfAdjoint ω)) (lattice_mass_support X hX ω)]
    rfl

def halfLineRamp (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (1 - ((n:ℝ)+1)*(t-a)))

theorem halfLineRamp_bounds (a : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ halfLineRamp a n t ∧ halfLineRamp a n t ≤ 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem tendsto_halfLineRamp (a t : ℝ) :
    Tendsto (fun n => halfLineRamp a n t) atTop (nhds ((Iic a).indicator (fun _ => (1:ℝ)) t)) := by
  by_cases ht : t ≤ a
  · rw [indicator_of_mem (show t ∈ Iic a from ht)]
    have he (n : ℕ) : halfLineRamp a n t = 1 := by
      have h : ((n:ℝ)+1)*(t-a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
      unfold halfLineRamp
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simpa only [he] using tendsto_const_nhds (x := (1:ℝ)) (f := atTop)
  · rw [indicator_of_notMem (show t ∉ Iic a from ht)]
    have hpos : 0 < t-a := sub_pos.mpr (lt_of_not_ge ht)
    obtain ⟨N, hN⟩ := exists_nat_ge (1/(t-a))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : 1/(t-a) ≤ (n:ℝ)+1 := by
      have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hm := (div_le_iff₀ hpos).mp hn'
    unfold halfLineRamp
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem exists_polynomial_halfLine (B a : ℝ) (n : ℕ) :
    ∃ p : Polynomial ℝ, ∀ t ∈ Icc (-B) B,
      |p.eval t - halfLineRamp a n t| < ((n:ℝ)+1)⁻¹ := by
  apply exists_polynomial_near_of_continuousOn
  · unfold halfLineRamp
    fun_prop
  · positivity

theorem bounded_indicator_const (A : Set ℝ) (hA : MeasurableSet A) (c : ℂ) :
    BorelBounded (A.indicator (fun _ => c)) := by
  refine ⟨measurable_const.indicator hA, ‖c‖, fun t => ?_⟩
  by_cases ht : t ∈ A <;> simp [ht]

namespace Resolution
variable {ι : Type} {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)

theorem indicator_apply_eq_proj (A : Set ℝ) (hA : MeasurableSet A) :
    S.apply (A.indicator (fun _ => (1:ℂ))) (bounded_indicator_const A hA 1) = S.proj A hA := by
  have he : (fun t => ∑ _ : Unit, A.indicator (fun _ => (1:ℂ)) t) =
      A.indicator (fun _ => (1:ℂ)) := by funext t; simp
  have h := S.simple Unit (fun _ => A) (fun _ => hA) (fun _ => 1)
    (he.symm ▸ bounded_indicator_const A hA 1)
  exact (S.apply_congr (bounded_indicator_const A hA 1)
    (he.symm ▸ bounded_indicator_const A hA 1) he.symm).trans (by simpa using h)

end Resolution

theorem measurable_halfLine_proj_entry {d : ℕ} (X : Calculus) (hX : SpectralSupport X)
    (a : ℝ) (x y : Site d) :
    Measurable fun ω : Config d => (latticeResolution X ω).proj (Iic a) measurableSet_Iic (delta y) x := by
  let B : ℝ := 4*d
  have hB : 0 ≤ B := by dsimp [B]; positivity
  choose p hp using exists_polynomial_halfLine B a
  apply measurable_of_tendsto_metrizable
    (fun n => measurable_clippedPolynomial_entry X hX (p n) x y)
  apply tendsto_pi_nhds.mpr
  intro ω
  let S := latticeResolution X ω
  have hsupp : ∀ᵐ t ∂S.mass (delta y), t ∈ Icc (-B) B :=
    ae_iff.mpr (lattice_mass_support X hX ω (delta y))
  have he : ∀ᵐ t ∂S.mass (delta y), Tendsto
      (fun n => clippedPolynomial B (p n) t) atTop
      (nhds ((Iic a).indicator (fun _ => (1:ℂ)) t)) := by
    filter_upwards [hsupp] with t ht
    have herr : Tendsto (fun n => (p n).eval t - halfLineRamp a n t) atTop (nhds 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ =>
          show (n:ℝ) ≤ (n:ℝ)+1 by linarith) tendsto_natCast_atTop_atTop))
      rw [Real.norm_eq_abs]
      exact (hp n t ht).le
    have hp' := herr.add (tendsto_halfLineRamp a t)
    have hp'' : Tendsto (fun n => (p n).eval t) atTop
        (nhds ((Iic a).indicator (fun _ => (1:ℝ)) t)) := by
      simpa only [sub_add_cancel, zero_add] using hp'
    have h := (Complex.continuous_ofReal.tendsto _).comp hp''
    by_cases ha : t ∈ Iic a <;> simpa [clippedPolynomial, ht, ha, Function.comp_def] using h
  have hb : ∀ᵐ t ∂S.mass (delta y), ∀ n,
      ‖clippedPolynomial B (p n) t - (Iic a).indicator (fun _ => (1:ℂ)) t‖ ≤ 3 := by
    filter_upwards [hsupp] with t ht n
    apply (norm_sub_le _ _).trans
    have hpn : ‖clippedPolynomial B (p n) t‖ ≤ 2 := by
      rw [clippedPolynomial, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
      have h := abs_sub_abs_le_abs_sub ((p n).eval t) (halfLineRamp a n t)
      have hε : ((n:ℝ)+1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hr := halfLineRamp_bounds a n t
      rw [abs_of_nonneg hr.1] at h
      linarith [hp n t ht]
    have ha : ‖(Iic a).indicator (fun _ => (1:ℂ)) t‖ ≤ 1 := by
      by_cases h : t ∈ Iic a <;> simp [h]
    linarith
  have h := S.tendsto_apply_entry (bounded_indicator_const (Iic a) measurableSet_Iic 1)
    (fun n => bounded_clippedPolynomial hB (p n)) (delta y) x (by norm_num : 0 ≤ (3:ℝ)) hb he
  rw [S.indicator_apply_eq_proj] at h
  exact h

end QuantumPercolation
