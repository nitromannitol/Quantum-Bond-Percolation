import QuantumPercolation.Finite.CubeSlowMode

/-! The algebraic cube mode constructions admit eigenfunctions without
exponential decay, including modes supported on one open component. -/
namespace QuantumPercolation.Finite
open LatticeProb
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ}

/-- Exponential decay about any center implies decay about the origin. -/
theorem latticeDecay_of_center {u : Waves (Site d)} {γ : ℝ} (hγ : 0 < γ)
    (a : Site d) {C : ℝ} (hC : 0 < C)
    (hdec : ∀ x, ‖u x‖ ≤ C * Real.exp (-γ*latticeDist x a)) :
    LatticeDecay (fun x : Site d => x) γ u := by
  refine ⟨C * Real.exp (γ*latticeDist a 0),by positivity,fun x => (hdec x).trans ?_⟩
  have ht : (latticeDist x 0:ℝ) ≤ (latticeDist x a:ℝ) + (latticeDist a 0:ℝ) :=
    by exact_mod_cast latticeDist_triangle x a 0
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le

/-- Infinitely many occurrences of bounded-radius normalized eigenmodes
supported in T yield one eigenvector in T lacking exponential decay. -/
theorem exists_cube_nondecay (ω : Config d) {energy : ℝ} {A T : Set (Site d)}
    (hA : A.Infinite) (r : ℕ)
    (hmode : ∀ c ∈ A, ∃ u : Waves (Site d), ‖u‖ = 1 ∧
      H ω u = (energy : ℂ) • u ∧ (∀ x ∉ largeCubeFinset c r, u x = 0) ∧
      (∀ x ∉ T, u x = 0)) :
    ∃ w : Waves (Site d), H ω w = (energy : ℂ) • w ∧ w ≠ 0 ∧
      (∀ x ∉ T, w x = 0) ∧
      ∀ γ : ℝ, 0 < γ → ¬ LatticeDecay (fun x : Site d => x) γ w := by
  obtain ⟨c,hc,hdis,hfar⟩ := exists_disjoint_largeCubes hA r
  choose u hn he hsupp hT using fun j => hmode (c j) (hc j)
  let S := fun j => largeCubeFinset (c j) r
  have hd : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    exact Finset.disjoint_left.mpr (Set.disjoint_left.mp (hdis hij))
  have horth : Orthonormal ℂ u := ⟨hn,fun i j hij =>
    inner_eq_zero_of_disjoint_support (hdis hij) (hsupp i) (hsupp j)⟩
  let w := ∑' j, harmonicCoeff j • u j
  have hnd (γ : ℝ) (hγ : 0 < γ) : ¬ LatticeDecay (fun x : Site d => x) γ w :=
    harmonic_modes_not_decay u horth S hd hsupp ((2*r+1)^d)
      (fun j => (card_largeCubeFinset _ _).le) hfar hγ
  refine ⟨w,harmonic_modes_eigen ω u horth he,?_,fun x hx => harmonic_modes_zero_off u horth hT hx,hnd⟩
  intro hw
  apply hnd 1 zero_lt_one
  refine ⟨1,zero_lt_one,fun x => ?_⟩
  rw [hw]
  simp [Real.exp_nonneg]

/-- The isolated cube pattern gives an actual non-exponentially-decaying
full-lattice eigenvector. -/
theorem isolatedCube_nondecay (ω : Config d) (n : ℕ)
    (hA : {c : Site d | IsolatedCubePattern ω c n}.Infinite)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n)) (hnorm : ‖v‖ = 1)
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    ∃ w : Waves (Site d), H ω w = (energy : ℂ) • w ∧ w ≠ 0 ∧
      ∀ γ : ℝ, 0 < γ → ¬ LatticeDecay (fun x : Site d => x) γ w := by
  obtain ⟨w,he,hw,_,hnd⟩ := exists_cube_nondecay ω (T := Set.univ) hA n (fun c hc => by
    obtain ⟨u,hn,he,hu⟩ := (show IsolatedCubePattern ω c n from hc).exists_eigenvector v hnorm hv
    refine ⟨u,hn,he,?_,fun x hx => (hx (Set.mem_univ x)).elim⟩
    intro x hx
    apply hu x
    rintro ⟨i,rfl⟩
    exact hx (cubeEmbedding_mem_largeCube c i))
  exact ⟨w,he,hw,hnd⟩

/-- The reflected-pair eigenvector superposition stays in the given
component and fails every positive exponential decay rate. -/
theorem reflectedCube_nondecay_in_cluster (ω : Config d) (a : Site d)
    (n : ℕ) (hn : 0 < n) (axis : Fin d) {A : Set (Site d)} (hA : A.Infinite)
    (hAcluster : A ⊆ cluster ω a)
    (hpattern : ∀ c ∈ A, ReflectedCubePattern ω c axis n hn)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n)) (hnorm : ‖v‖ = 1)
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    ∃ w : Waves (Site d), H ω w = (energy : ℂ) • w ∧ w ≠ 0 ∧
      (∀ x ∉ cluster ω a, w x = 0) ∧
      ∀ γ : ℝ, 0 < γ → ¬ LatticeDecay (fun x : Site d => x) γ w := by
  apply exists_cube_nondecay ω hA n
  intro c hc
  obtain ⟨u,hnu,he,hu⟩ := (hpattern c hc).exists_eigenvector v hnorm hv
  refine ⟨u,hnu,he,fun x hx => hu x (fun h => hx (reflectedPairSupport_subset_largeCube c axis n h)),?_⟩
  intro x hx
  apply hu x
  intro h
  apply hx
  have hm := (hpattern c hc).subset_cluster h
  rwa [cluster_eq_of_mem ω (hAcluster hc)] at hm

end
end QuantumPercolation.Finite
