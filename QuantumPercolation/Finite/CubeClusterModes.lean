import QuantumPercolation.Finite.CubeModes

/-! Disjoint reflected-pair modes in one actual open component. -/

namespace QuantumPercolation.Finite

open LatticeProb
open scoped InnerProductSpace

variable {d : ℕ}

/-- The infinitely many disjoint reflected modes can all be chosen
with support in the same component whenever their centers are in
that component. This is the precise input for restriction to the
infinite-cluster Hilbert space. -/
theorem exists_reflectedCube_modes_in_cluster (ω : Config d) (a : Site d)
    (n : ℕ) (hn : 0 < n) (axis : Fin d) {A : Set (Site d)} (hA : A.Infinite)
    (hAcluster : A ⊆ cluster ω a)
    (hpattern : ∀ c ∈ A, ReflectedCubePattern ω c axis n hn)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n)) (hnorm : ‖v‖ = 1)
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    ∃ c : ℕ → Site d, ∃ u : ℕ → Waves (Site d),
      (∀ j, c j ∈ A) ∧ Orthonormal ℂ u ∧ (∀ j, H ω (u j) = (energy : ℂ) • u j) ∧
      (∀ j x, x ∉ cluster ω a → u j x = 0) ∧
      (∀ j x, x ∉ largeCubeFinset (c j) n → u j x = 0) ∧
      (∀ j x, x ∈ largeCubeFinset (c j) n → j^2 ≤ latticeDist x 0) := by
  obtain ⟨c,hc,hdisj,hfar⟩ := exists_disjoint_largeCubes hA n
  choose u hun hue hus using fun j =>
    (hpattern (c j) (hc j)).exists_eigenvector v hnorm hv
  have hbox (j : ℕ) (x : Site d) (hx : x ∉ largeCubeFinset (c j) n) : u j x = 0 :=
    hus j x (fun h => hx (reflectedPairSupport_subset_largeCube (c j) axis n h))
  have horth : Orthonormal ℂ u := ⟨hun, fun i j hij =>
    inner_eq_zero_of_disjoint_support (hdisj hij) (hbox i) (hbox j)⟩
  refine ⟨c,u,hc,horth,hue,?_,hbox,hfar⟩
  intro j x hx
  apply hus j x
  intro hx'
  apply hx
  have hmem := (hpattern (c j) (hc j)).subset_cluster hx'
  rwa [cluster_eq_of_mem ω (hAcluster (hc j))] at hmem

end QuantumPercolation.Finite
