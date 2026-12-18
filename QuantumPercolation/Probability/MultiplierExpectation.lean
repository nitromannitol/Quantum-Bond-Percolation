import QuantumPercolation.LatticeEnvelope
import QuantumPercolation.LatticeMoment

/-! The averaged multiplier bound follows from the uniform radius
moment and the pointwise stretched-distance estimate. -/

namespace QuantumPercolation

open MeasureTheory LatticeProb

variable {d : ℕ} {p : unitInterval}

theorem envelope_nonneg {ι : Type} [DecidableEq ι] {T : Waves ι →L[ℂ] Waves ι}
    (S : Resolution T) (I : Set ℝ) (x y : ι) : 0 ≤ S.envelope I x y := by
  have hz : Admissible I (fun _ => (0 : ℂ)) := ⟨measurable_const, by simp, by simp⟩
  exact (norm_nonneg _).trans (S.entry_le_envelope hz x y)

/-- Integrating the pointwise multiplier envelope uses only its
measurability and the uniform stretched-exponential radius moment. -/
theorem integral_lattice_envelope_le (X : Calculus) (I : Set ℝ) (hd : 0 < d)
    (R : Config d → Site d → ℝ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hMoment : uniformMoment (bondLaw d p) R c)
    (hmeas : ∀ x y : Site d, Measurable fun ω => (latticeResolution X ω).envelope I x y)
    (hpoint : ∀ᵐ ω ∂bondLaw d p, ∀ x y,
      (latticeResolution X ω).envelope I x y ≤
        Real.exp (-γ * max ((latticeDist x y : ℝ) - R ω x) 0)) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ x y : Site d,
      Integrable (fun ω => (latticeResolution X ω).envelope I x y) (bondLaw d p) ∧
      (∫ ω, (latticeResolution X ω).envelope I x y ∂bondLaw d p) ≤
        K * Real.exp (-k * (latticeDist x y : ℝ)^stretch d) := by
  obtain ⟨C, hC⟩ := hMoment
  let ν := stretch d
  let k := min (γ/2) (c / (2:ℝ)^ν)
  have hν : 0 < ν := by unfold ν stretch; positivity
  have hν₁ : ν ≤ 1 := by
    unfold ν stretch
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (div_le_one₀ (by positivity : 0 < (20:ℝ)*d)).mpr (by linarith)
  have h2 : 0 < (2:ℝ)^ν := Real.rpow_pos_of_pos (by norm_num) _
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  refine ⟨1 + |C|, k, by positivity, hk, fun x y => ?_⟩
  let r : ℝ := latticeDist x y
  let F := fun ω => (latticeResolution X ω).envelope I x y
  let M := fun ω => Real.exp (c * R ω x ^ ν)
  let g := fun ω => Real.exp (-γ*r/2) + M ω * Real.exp (-c*(r/2)^ν)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hF : Integrable F (bondLaw d p) := by
    apply (integrable_const (1:ℝ)).mono' (hmeas x y).aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_of_nonneg (envelope_nonneg _ _ _ _)]
      exact (latticeResolution X ω).envelope_le_one _ _ _)
  have hM := (hC x).2.2.1
  have hg : Integrable g (bondLaw d p) :=
    (integrable_const _).add (hM.mul_const _)
  have hFg : ∀ᵐ ω ∂bondLaw d p, F ω ≤ g ω := by
    filter_upwards [hpoint] with ω hp
    by_cases h : R ω x ≤ r/2
    · refine (hp x y).trans ?_
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      apply Real.exp_le_exp.mpr
      have hmax : r/2 ≤ max (r - R ω x) 0 :=
        (show r/2 ≤ r-R ω x by linarith).trans (le_max_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left hmax hγ.le]
    · refine ((latticeResolution X ω).envelope_le_one _ _ _).trans ?_
      have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ r/2) (le_of_not_ge h) hν.le
      have he : 1 ≤ M ω * Real.exp (-c*(r/2)^ν) := by
        change 1 ≤ Real.exp (c * R ω x ^ ν) * Real.exp (-c*(r/2)^ν)
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
      exact he.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hrpow : r ^ ν ≤ r := by
    by_cases h : r = 0
    · rw [h, Real.zero_rpow hν.ne']
    · have hr₁ : 1 ≤ r := by
        have hi : 0 < latticeDist x y := by
          have hh : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
          change (0 : ℝ) < (latticeDist x y : ℝ) at hh
          exact_mod_cast hh
        change (1 : ℝ) ≤ (latticeDist x y : ℝ)
        exact_mod_cast (Nat.succ_le_of_lt hi)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr₁ hν₁
  have hfast : Real.exp (-γ*r/2) ≤ Real.exp (-k*r^ν) := by
    apply Real.exp_le_exp.mpr
    have hkle : k ≤ γ/2 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left hrpow hk.le,
      mul_le_mul_of_nonneg_right hkle hr]
  have hslow : Real.exp (-c*(r/2)^ν) ≤ Real.exp (-k*r^ν) := by
    apply Real.exp_le_exp.mpr
    rw [Real.div_rpow hr (by norm_num : (0:ℝ) ≤ 2)]
    have hkle : k ≤ c / (2:ℝ)^ν := min_le_right _ _
    have hpow := mul_le_mul_of_nonneg_right hkle (Real.rpow_nonneg hr ν)
    linarith [show c / (2:ℝ)^ν * r^ν = c * (r^ν/(2:ℝ)^ν) by ring]
  refine ⟨hF, (integral_mono_ae hF hg hFg).trans ?_⟩
  unfold g
  rw [integral_add (integrable_const _) (hM.mul_const _), integral_const, probReal_univ,
    one_smul, integral_mul_const]
  have hMC : (∫ ω, M ω ∂bondLaw d p) ≤ |C| := (hC x).2.2.2.trans (le_abs_self _)
  calc
    _ ≤ Real.exp (-k*r^ν) + |C| * Real.exp (-k*r^ν) := add_le_add hfast
      (mul_le_mul hMC hslow (Real.exp_pos _).le (abs_nonneg _))
    _ = _ := by ring

end QuantumPercolation
