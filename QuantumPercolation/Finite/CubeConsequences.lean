import QuantumPercolation.Finite.CubeConsequencesTransfer
import QuantumPercolation.CubeRecurrence

/-! The deterministic algebraic energies accumulate at zero, with almost
sure infinite multiplicity and absence of exponential decay in their
eigenspaces. -/
namespace QuantumPercolation.Finite
open LatticeProb MeasureTheory Filter Set Module.End
open scoped Cardinal Topology InnerProductSpace
noncomputable section
variable {d : ℕ} {p : unitInterval}

/-- The ground energies of side-(n+1) cubes form a deterministic positive
algebraic sequence approaching zero, with normalized real eigenvectors. -/
theorem exists_cube_energy_sequence (hd : 0 < d) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      (∀ n, 0 < E n ∧ IsAlgebraic ℚ (E n)) ∧
      ∀ n, ∃ v : EuclideanSpace ℝ (CubeIndex d (n+1)), ‖v‖ = 1 ∧
        (cubeHamiltonian d (n+1)).toEuclideanLin v = E n • v := by
  choose E halg hpos hbound hmin v hnorm hv using
    fun n : ℕ => exists_cube_ground_energy hd (Nat.succ_pos n)
  refine ⟨E,?_,fun n => ⟨hpos n,halg n⟩,fun n => ⟨v n,hnorm n,hv n⟩⟩
  exact squeeze_zero (fun n => (hpos n).le) hbound
    ((tendsto_const_div_atTop_nhds_zero_nat (2*(d:ℝ))).comp (tendsto_add_atTop_nat 1))

/-- The full lattice almost surely contains infinitely many disjoint copies
of each isolated cube. The common eigenvalue has infinite multiplicity
and the eigenspace contains a wave without any exponential decay rate. -/
theorem ae_cube_lattice_consequences (hd : 0 < d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      (∀ n, 0 < E n ∧ IsAlgebraic ℚ (E n)) ∧
      ∀ᵐ ω ∂bondLaw d p, ∀ n,
        Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace (H ω).toLinearMap (E n:ℂ)) ∧
        ∃ w : Waves (Site d), H ω w = (E n:ℂ) • w ∧ w ≠ 0 ∧
          ∀ γ : ℝ, 0 < γ → ¬ LatticeDecay (fun x : Site d => x) γ w := by
  obtain ⟨E,hlim,hE,hv⟩ := exists_cube_energy_sequence hd
  refine ⟨E,hlim,hE,?_⟩
  filter_upwards [ae_isolated_cubes hd hp hp'] with ω hω
  intro n
  obtain ⟨v,hnorm,he⟩ := hv n
  exact ⟨isolatedCube_infinite_multiplicity ω (n+1) (hω (n+1)) v hnorm he,
    isolatedCube_nondecay ω (n+1) (hω (n+1)) v hnorm he⟩

/-- On the unique infinite component, all the recurring attached pairs
occur in that same component. The compressed operator has infinite
multiplicity at every chosen cube energy, and some eigenvector there
fails both lattice and chemical exponential decay. -/
theorem ae_cube_component_consequences (hd : 2 ≤ d) (hp : criticalProbability d < p)
    (hp' : (p:ℝ) < 1) (huniq : UniquenessInput d p) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      (∀ n, 0 < E n ∧ IsAlgebraic ℚ (E n)) ∧
      ∀ᵐ ω ∂bondLaw d p, ∀ a : Site d, (cluster ω a).Infinite → ∀ n,
        Cardinal.aleph0 ≤ Module.rank ℂ
          (eigenspace (compression ω (cluster ω a)).toLinearMap (E n:ℂ)) ∧
        ∃ w : Waves (cluster ω a), compression ω (cluster ω a) w = (E n:ℂ) • w ∧ w ≠ 0 ∧
          (∀ γ : ℝ, 0 < γ → ¬ LatticeDecay Subtype.val γ w) ∧
          (∀ γ : ℝ, 0 < γ → ¬ GraphDecay ω (cluster ω a) γ w) := by
  obtain ⟨E,hlim,hE,hv⟩ := exists_cube_energy_sequence (d := d) (by omega)
  let axis : Fin d := ⟨0,by omega⟩
  refine ⟨E,hlim,hE,?_⟩
  filter_upwards [ae_attached_pairs hd hp hp' axis,ae_unique_infinite hp huniq] with ω hω hu
  intro a ha n
  let A := {c : Site d | ReflectedCubePattern ω c axis (n+1) (Nat.succ_pos n) ∧ (cluster ω c).Infinite}
  have hA : A.Infinite := hω (n+1) (Nat.succ_pos n)
  obtain ⟨b,_,hunique⟩ := hu
  have hAcluster : A ⊆ cluster ω a := by
    intro c hc
    have heq : cluster ω c = cluster ω a := (hunique c hc.2).trans (hunique a ha).symm
    rw [← heq]
    exact mem_cluster_self ω c
  have hpattern : ∀ c ∈ A, ReflectedCubePattern ω c axis (n+1) (Nat.succ_pos n) :=
    fun c hc => hc.1
  obtain ⟨v,hnorm,he⟩ := hv n
  obtain ⟨_,u,_,horth,heig,hsupp,_,_⟩ := exists_reflectedCube_modes_in_cluster ω a
    (n+1) (Nat.succ_pos n) axis hA hAcluster hpattern v hnorm he
  obtain ⟨w,hwe,hwn,hws,hnd⟩ := reflectedCube_nondecay_in_cluster ω a
    (n+1) (Nat.succ_pos n) axis hA hAcluster hpattern v hnorm he
  exact ⟨component_rank_of_supported_modes ω a u horth heig hsupp,
    component_nondecay_of_supported_mode ω a w hwe hwn hws hnd⟩

end
end QuantumPercolation.Finite
