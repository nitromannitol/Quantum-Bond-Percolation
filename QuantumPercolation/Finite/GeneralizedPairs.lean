import QuantumPercolation.Finite.GeneralizedResidual

/-! The two-point bound for pointwise solutions, with the finite truncation
volume absorbed into the strict exponential margin. -/
namespace QuantumPercolation.Finite
open Filter Set
noncomputable section
variable {d : ℕ}

theorem generalized_center_le (hd : 0 < d) (ω : Config d)
    {u : CellIndex d → ℂ} {z a b m M : ℝ}
    (hz : Transcendental ℚ z) (hu : ∀ x, cellPointAction ω u x = (z : ℂ) * u x)
    {s : ℕ} (hs : 2 ≤ s) (x c : CellIndex d) (hc : cellDist x c ≤ s)
    (hgood : z ∈ Icc a b \ badBox ω c a b m s)
    (hM : ∀ v, cellDist x v ≤ 2*s → ‖u v‖ ≤ M) :
    ‖u c‖ ≤ surface d s m * ((cellBall x (2*s)).card * M) := by
  let R := cellBall x (2*s)
  let Q := centerBox c s
  let C : Q := ⟨c, center_mem c (by omega)⟩
  let w := truncateWave R u
  have hnear : ∀ y ∈ Q, ∀ v, cellDist y v ≤ 1 → v ∈ R :=
    fun y hy v hv => boxNeighbor_mem_ball hs hc hy hv
  have hw := truncateWave_equation ω hu Q R hnear
  have hcR := hnear c C.property c (by simp)
  have hnorm : ‖w‖ ≤ R.card * M := norm_truncateWave_le R u
    (fun v hv => hM v ((mem_cellBall (by omega)).mp hv))
  have h₀ : z ∈ Icc a b \ polynomialBad a b (boxPolynomial ω Q C (boxThreshold m s)) := by
    simpa only [badBox, dif_pos (show 0 < s by omega)] using hgood
  have h := generalized_good_box_le ω Q C hz (Real.exp_pos _).le h₀ hw
  have hval : w c = u c := by
    change truncateWave R u c = u c
    rw [truncateWave_apply, if_pos hcR]
  rw [show C.val = c from rfl, hval] at h
  exact h.trans (mul_le_mul (centered_surface hd c hs m) hnorm (norm_nonneg _)
    (surface_nonneg _ _ _))

/-- The surface times the finite truncation volume is still exponentially
small at rate m/8, uniformly in the anchor. -/
theorem eventually_surface_volume (d : ℕ) (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ s : ℕ in atTop, ∀ x : CellIndex d,
      surface d s m * (cellBall x (2*s)).card ≤ Real.exp (-(m/8) * s) := by
  let C : ℝ := (2:ℝ)^(d-1) * (2*d) * gammaTop d * (2:ℝ)^(d-1) * 5^d
  filter_upwards [eventually_ge_atTop 2, absorb_surface C (d-1+d) hm] with s hs hab
  intro x
  have hcard : ((cellBall x (2*s)).card : ℝ) ≤ (2:ℝ)^(d-1) * (5 * (s:ℝ))^d := by
    rw [card_cellBall x _ hd (by omega)]
    push_cast
    gcongr
    have hh : (2:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  calc
    _ ≤ surface d s m * ((2:ℝ)^(d-1) * (5 * (s:ℝ))^d) :=
      mul_le_mul_of_nonneg_left hcard (surface_nonneg _ _ _)
    _ = C * (s:ℝ)^(d-1+d) * Real.exp (-m*s/4) := by
      unfold surface boxThreshold C
      push_cast
      rw [pow_add, mul_pow]
      ring
    _ ≤ _ := hab

/-- Exact two-point estimate at the side equal to the cell distance. The
bound holds for any common upper bound of the values on the 2s ball. -/
theorem eventually_generalized_pair (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ s : ℕ in atTop, ∀ (ω : Config d) (x y : CellIndex d) (a b z : ℝ),
      cellDist x y = s → Disjoint (badBox ω x a b m s) (badBox ω y a b m s) →
      z ∈ Icc a b → Transcendental ℚ z → ∀ u : CellIndex d → ℂ,
      (∀ v, cellPointAction ω u v = (z : ℂ) * u v) →
      ∀ M : ℝ, (∀ v, cellDist x v ≤ 2*s → ‖u v‖ ≤ M) →
        ‖u x * u y‖ ≤ Real.exp (-(m/8) * s) * M^2 := by
  filter_upwards [eventually_ge_atTop 2, eventually_surface_volume d hd hm] with s hs hsurf
  intro ω x y a b z hxy hdis hz htrans u hu M hM
  have hx := hM x (by simp)
  have hy := hM y (by omega)
  have hM₀ := (norm_nonneg _).trans hx
  have hsize : surface d s m * ((cellBall x (2*s)).card * M) ≤
      Real.exp (-(m/8) * s) * M := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsurf x) hM₀
  rw [norm_mul]
  by_cases hgood : z ∈ badBox ω x a b m s
  · have hgood' : z ∉ badBox ω y a b m s := fun h => Set.disjoint_left.mp hdis hgood h
    have h := (generalized_center_le hd ω htrans hu hs x y hxy.le ⟨hz,hgood'⟩ hM).trans hsize
    calc
      _ ≤ M * (Real.exp (-(m/8) * s) * M) :=
        mul_le_mul hx h (norm_nonneg _) hM₀
      _ = _ := by ring
  · have h := (generalized_center_le hd ω htrans hu hs x x (by simp) ⟨hz,hgood⟩ hM).trans hsize
    calc
      _ ≤ (Real.exp (-(m/8) * s) * M) * M :=
        mul_le_mul h hy (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The finite maximum of absolute values used in the two-point estimate. -/
def ballMaximum (u : CellIndex d → ℂ) (x : CellIndex d) (r : ℕ) : ℝ :=
  ↑((cellBall x r).sup fun v => ‖u v‖₊)

theorem norm_le_ballMaximum (u : CellIndex d → ℂ) {x v : CellIndex d} {r : ℕ}
    (hr : 1 ≤ r) (hv : cellDist x v ≤ r) : ‖u v‖ ≤ ballMaximum u x r := by
  exact_mod_cast Finset.le_sup (f := fun v => ‖u v‖₊) ((mem_cellBall hr).mpr hv)

theorem eventually_generalized_pair_max (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ s : ℕ in atTop, ∀ (ω : Config d) (x y : CellIndex d) (a b z : ℝ),
      cellDist x y = s → Disjoint (badBox ω x a b m s) (badBox ω y a b m s) →
      z ∈ Icc a b → Transcendental ℚ z → ∀ u : CellIndex d → ℂ,
      (∀ v, cellPointAction ω u v = (z : ℂ) * u v) →
        ‖u x * u y‖ ≤ Real.exp (-(m/8) * s) * (ballMaximum u x (2*s))^2 := by
  filter_upwards [eventually_ge_atTop 2,eventually_generalized_pair hd hm] with s hs hp
  intro ω x y a b z hxy hbad hz ht u hu
  exact hp ω x y a b z hxy hbad hz ht u hu _
    (fun v hv => norm_le_ballMaximum u (by omega) hv)

end
end QuantumPercolation.Finite
