import QuantumPercolation.Finite.CubeEnergy
import QuantumPercolation.Finite.CubeWave

/-! Extending the finite cube mode to an actual isolated cube or a
reflected pair attached at one exterior vertex. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix
open scoped InnerProductSpace Classical

variable {d n : ℕ}

/-- The prescribed internal bonds give precisely the all-open cube
matrix on the embedded cube. -/
def CubeInternalBonds (ω : Config d) (e : CubeIndex d n ↪ Site d) : Prop :=
  ∀ i j, (openGraph ω).Adj (e i) (e j) ↔ (lattice d).Adj (cubeSite i) (cubeSite j)

/-- Neighboring exterior vertices do not contribute to the interior
equation of the zero-extended eigenvector. -/
theorem H_embeddedCubeWave_inside (ω : Config d) (e : CubeIndex d n ↪ Site d)
    (hopen : CubeInternalBonds ω e) {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n))
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) (i : CubeIndex d n) :
    H ω (embeddedCubeWave e (⇑v)) (e i) = (energy : ℂ) * v i := by
  have he : cubeHamiltonian d n *ᵥ ⇑v = energy • ⇑v := congrArg WithLp.ofLp hv
  rw [cubeHamiltonian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  have hi := congrFun he i
  change 2 * (d : ℝ) * v i - ∑ j, cubeAdjacency d n i j * v j = energy * v i at hi
  have hs : ∑ j, (v j : ℂ) * (if (openGraph ω).Adj (e i) (e j) then 1 else 0) =
      ((∑ j, cubeAdjacency d n i j * v j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [cubeAdjacency_eq_indicator]
    by_cases hij : (lattice d).Adj (cubeSite i) (cubeSite j)
    · simp [hij, (hopen i j).mpr hij]
    · have hn : ¬(openGraph ω).Adj (e i) (e j) := fun h => hij ((hopen i j).mp h)
      simp [hij, hn]
  rw [H_apply, hamiltonian, embeddedCubeWave_at, adjacency_embeddedCubeWave, hs]
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat] using
    congrArg Complex.ofReal hi

/-- An isolated all-open cube extends by zero to a lattice
eigenfunction with the same energy. -/
theorem embeddedCubeWave_isolated_eigen (ω : Config d) (e : CubeIndex d n ↪ Site d)
    (hopen : CubeInternalBonds ω e)
    (hclosed : ∀ x ∉ Set.range e, ∀ i, ¬(openGraph ω).Adj x (e i))
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n))
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    H ω (embeddedCubeWave e (⇑v)) = (energy : ℂ) • embeddedCubeWave e (⇑v) := by
  apply lp.ext
  funext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hx
    rw [H_embeddedCubeWave_inside ω e hopen v hv i, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, embeddedCubeWave_at]
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, H_apply, hamiltonian,
      adjacency_embeddedCubeWave, embeddedCubeWave_outside _ _ hx]
    simp [hclosed x hx]

/-- A cube with a single connection to a common exterior vertex has
an explicit residual at that vertex. -/
theorem embeddedCubeWave_connector_residual (ω : Config d) (e : CubeIndex d n ↪ Site d)
    (hopen : CubeInternalBonds ω e) (c : Site d) (k : CubeIndex d n) (hc : c ∉ Set.range e)
    (hattach : ∀ x ∉ Set.range e, ∀ i,
      (openGraph ω).Adj x (e i) ↔ x = c ∧ i = k)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n))
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    H ω (embeddedCubeWave e (⇑v)) =
      (energy : ℂ) • embeddedCubeWave e (⇑v) - (v k : ℂ) • delta c := by
  classical
  apply lp.ext
  funext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hx
    rw [H_embeddedCubeWave_inside ω e hopen v hv i, lp.coeFn_sub,
      Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, embeddedCubeWave_at]
    have hne : e i ≠ c := fun h => hc ⟨i, h⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, cube_delta_apply, if_neg hne, mul_zero, sub_zero]
  · rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, H_apply, hamiltonian,
      adjacency_embeddedCubeWave, embeddedCubeWave_outside _ _ hx, cube_delta_apply,
      mul_zero, zero_sub, mul_zero, zero_sub]
    by_cases hxc : x = c
    · subst x
      have hs : ∑ i, (v i : ℂ) * (if (openGraph ω).Adj c (e i) then 1 else 0) = v k := by
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
        · simp [(hattach c hx k).mpr ⟨rfl, rfl⟩]
        · intro j _ hj
          have hno : ¬(openGraph ω).Adj c (e j) := fun h => hj ((hattach c hx j).mp h).2
          simp [hno]
      rw [hs, if_pos rfl, mul_one]
    · have hno : ∀ i, ¬(openGraph ω).Adj x (e i) :=
        fun i h => hxc ((hattach x hx i).mp h).1
      simp [hno, hxc]

/-- The antisymmetric pair cancels the two residuals at the common
exterior vertex. Both modes use the same cube vector and energy. -/
theorem embeddedCubeWave_pair_eigen (ω : Config d) (e₁ e₂ : CubeIndex d n ↪ Site d)
    (hopen₁ : CubeInternalBonds ω e₁) (hopen₂ : CubeInternalBonds ω e₂)
    (c : Site d) (k : CubeIndex d n) (hc₁ : c ∉ Set.range e₁) (hc₂ : c ∉ Set.range e₂)
    (hattach₁ : ∀ x ∉ Set.range e₁, ∀ i, (openGraph ω).Adj x (e₁ i) ↔ x = c ∧ i = k)
    (hattach₂ : ∀ x ∉ Set.range e₂, ∀ i, (openGraph ω).Adj x (e₂ i) ↔ x = c ∧ i = k)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n))
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    H ω (embeddedCubeWave e₁ (⇑v) - embeddedCubeWave e₂ (⇑v)) =
      (energy : ℂ) • (embeddedCubeWave e₁ (⇑v) - embeddedCubeWave e₂ (⇑v)) := by
  rw [map_sub, embeddedCubeWave_connector_residual ω e₁ hopen₁ c k hc₁ hattach₁ v hv,
    embeddedCubeWave_connector_residual ω e₂ hopen₂ c k hc₂ hattach₂ v hv, smul_sub]
  abel

theorem embeddedCubeWave_ne_zero (e : CubeIndex d n ↪ Site d)
    (v : EuclideanSpace ℝ (CubeIndex d n)) (hv : ‖v‖ = 1) :
    embeddedCubeWave e (⇑v) ≠ 0 := by
  intro hz
  have hvz : v = 0 := PiLp.ext fun i => by
    have he := congrArg (fun w : Waves (Site d) => w (e i)) hz
    rw [embeddedCubeWave_at] at he
    change (v i : ℂ) = 0 at he
    change v i = 0
    exact_mod_cast he
  simp [hvz] at hv

theorem embeddedCubeWave_pair_ne_zero (e₁ e₂ : CubeIndex d n ↪ Site d)
    (hdisj : Disjoint (Set.range e₁) (Set.range e₂))
    (v : EuclideanSpace ℝ (CubeIndex d n)) (hv : ‖v‖ = 1) :
    embeddedCubeWave e₁ (⇑v) - embeddedCubeWave e₂ (⇑v) ≠ 0 := by
  intro hz
  have hvz : v = 0 := PiLp.ext fun i => by
    have he := congrArg (fun w : Waves (Site d) => w (e₁ i)) hz
    have hnot : e₁ i ∉ Set.range e₂ :=
      fun h => Set.disjoint_left.mp hdisj ⟨i, rfl⟩ h
    rw [lp.coeFn_sub, Pi.sub_apply, embeddedCubeWave_at,
      embeddedCubeWave_outside _ _ hnot, sub_zero] at he
    change (v i : ℂ) = 0 at he
    change v i = 0
    exact_mod_cast he
  simp [hvz] at hv

/-- Normalize the lattice wave without changing its eigenvalue or
enlarging its support. -/
theorem exists_normalized_lattice_eigenvector (ω : Config d) {w : Waves (Site d)} (hw : w ≠ 0)
    {energy : ℝ} (he : H ω w = (energy : ℂ) • w) :
    ∃ u : Waves (Site d), ‖u‖ = 1 ∧ H ω u = (energy : ℂ) • u ∧
      ∀ x, w x = 0 → u x = 0 := by
  let c : ℂ := (‖w‖ : ℂ)⁻¹
  refine ⟨c • w, ?_, ?_, ?_⟩
  · rw [norm_smul]
    simp [c, norm_inv, Complex.norm_real,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [map_smul, he, smul_comm]
  · intro x hx
    simp [lp.coeFn_smul, hx]

end QuantumPercolation.Finite
