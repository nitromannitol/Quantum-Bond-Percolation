import QuantumPercolation.Cells
import QuantumPercolation.Component
import QuantumPercolation.SpectralResolution

/-! Parameters and pointwise decay conventions of Theorems 1.1 and 1.2. -/

namespace QuantumPercolation
open LatticeProb Set MeasureTheory
noncomputable section
variable {d : ℕ}

def gammaTop (d : ℕ) : ℝ := (2 * (d : ℝ)) ^ 2
def edgeWidth (d L : ℕ) : ℝ := 2 * d - Real.sqrt (gammaTop d - ((L : ℝ) ^ 5)⁻¹)
def squaredWindow (d L : ℕ) : Set ℝ := Icc (gammaTop d - ((L : ℝ) ^ 5)⁻¹) (gammaTop d)
def squaredEnergy (d : ℕ) (E : ℝ) := (2 * d - E) ^ 2
def stretch (d : ℕ) : ℝ := 1 / (20 * d)

def LatticeDecay {ι : Type} (site : ι → Site d) (γ : ℝ) (u : Waves ι) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, ‖u x‖ ≤ C * Real.exp (-γ * latticeDist (site x) 0)

def GraphDecay (ω : Config d) (s : Set (Site d)) (μ : ℝ) (u : Waves s) : Prop :=
  ∃ a : s, ∃ C : ℝ, 0 < C ∧ ∀ x : s, ‖u x‖ ≤ C * Real.exp (-μ * chemicalDist ω x a)

def uniformMoment (P : Measure (Config d)) (R : Config d → Site d → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : Site d, (∀ ω, 0 ≤ R ω x) ∧ Measurable (fun ω => R ω x) ∧
    Integrable (fun ω => Real.exp (c * R ω x ^ stretch d)) P ∧
    (∫ ω, Real.exp (c * R ω x ^ stretch d) ∂P) ≤ C

theorem edge_bounds {L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    0 < edgeWidth d L ∧ edgeWidth d L < 2 * d ∧
    2 * (d : ℝ) / (2 * d - edgeWidth d L) ≤ Real.sqrt 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hu := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 5) hl)
  have hp : 0 < ((L : ℝ) ^ 5)⁻¹ := by positivity
  unfold edgeWidth gammaTop
  have h : 0 < (2 * (d : ℝ)) ^ 2 - ((L : ℝ) ^ 5)⁻¹ := by nlinarith
  have hs := Real.sqrt_pos.mpr h
  have he := Real.sq_sqrt h.le
  refine ⟨by nlinarith, by linarith, ?_⟩
  rw [sub_sub_cancel, div_le_iff₀ hs]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), he]
  nlinarith

theorem squaredEnergy_bijOn {L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    BijOn (squaredEnergy d) (Icc 0 (edgeWidth d L)) (squaredWindow d L) := by
  have h := (edge_bounds hd hL).2.1
  have hp : 0 < gammaTop d - ((L : ℝ) ^ 5)⁻¹ := by
    apply Real.sqrt_pos.mp
    unfold edgeWidth at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro E ⟨hE, hE'⟩
    unfold edgeWidth at hE'
    have ha : Real.sqrt (gammaTop d - ((L : ℝ) ^ 5)⁻¹) ≤ 2 * d - E := by linarith
    have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
    rw [Real.sq_sqrt hp.le] at hb
    exact ⟨hb, pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans ha) (sub_le_self _ hE) 2⟩
  · rintro x ⟨_,hx⟩ y ⟨_,hy⟩ he
    unfold squaredEnergy at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he <;> linarith
  · rintro z ⟨hz,hz'⟩
    refine ⟨2 * d - Real.sqrt z, ⟨?_, ?_⟩, ?_⟩
    · exact sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, hz'⟩)
    · exact sub_le_sub_left (Real.sqrt_le_sqrt hz) _
    · rw [squaredEnergy, sub_sub_cancel, Real.sq_sqrt (hp.le.trans hz)]

theorem algebraic_squaredEnergy_iff (d : ℕ) (E : ℝ) :
    IsAlgebraic ℚ (squaredEnergy d E) ↔ IsAlgebraic ℚ E := by
  have ha : IsAlgebraic ℚ (2 * (d : ℝ)) := by
    simpa using (isAlgebraic_algebraMap (A := ℝ) (2 * (d : ℚ)))
  constructor
  · intro h
    have hb : IsAlgebraic ℚ (2 * (d : ℝ) - E) := IsAlgebraic.of_pow (n := 2) (by decide) h
    simpa using ha.sub hb
  · exact fun h => (ha.sub h).pow 2

end
end QuantumPercolation
