import QuantumPercolation.Finite.CubePrescription
import QuantumPercolation.Finite.CubeConnectivity
import QuantumPercolation.CellBoxes

/-! Deterministic selection of disjoint translated modes and the
resulting infinite-dimensional eigenspace. -/

namespace QuantumPercolation.Finite

open LatticeProb Module.End
open scoped InnerProductSpace Cardinal

variable {d n : ℕ}

/-- The finite coordinate cube is the sup-metric ball in the lattice. -/
theorem mem_largeCubeFinset_iff_latticeDist (c : Site d) (r : ℕ) (x : Site d) :
    x ∈ largeCubeFinset c r ↔ latticeDist x c ≤ r := by
  rw [mem_largeCubeFinset, latticeDist_le_iff]
  constructor
  · intro h i
    have hi := h i
    omega
  · intro h i
    have hi := h i
    omega

/-- An infinite set of centers admits a sequence of disjoint
radius-r boxes, all of whose sites eventually lie beyond j². -/
theorem exists_disjoint_largeCubes {A : Set (Site d)} (hA : A.Infinite) (r : ℕ) :
    ∃ c : ℕ → Site d, (∀ j, c j ∈ A) ∧
      Pairwise (fun i j => Disjoint (largeCubeFinset (c i) r : Set (Site d))
        (largeCubeFinset (c j) r : Set (Site d))) ∧
      ∀ j x, x ∈ largeCubeFinset (c j) r → j^2 ≤ latticeDist x 0 := by
  classical
  have hp (R : ℕ) : ∃ x ∈ A, R < latticeDist x 0 := by
    have hdiff : (A \ (largeCubeFinset (0 : Site d) R : Set (Site d))).Infinite :=
      hA.sdiff (largeCubeFinset (0 : Site d) R).finite_toSet
    obtain ⟨x, hx, hx'⟩ := hdiff.nonempty
    exact ⟨x, hx, lt_of_not_ge (fun he => hx' ((mem_largeCubeFinset_iff_latticeDist 0 R x).mpr he))⟩
  choose pick hpA hpR using hp
  let c : ℕ → Site d := Nat.rec (pick (r+1)) (fun j z =>
    pick (latticeDist z 0 + 2*r + (j+1)^2 + 1))
  have hc (j : ℕ) : c j ∈ A := by
    cases j with
    | zero => exact hpA _
    | succ j => exact hpA _
  have hstep (j : ℕ) : latticeDist (c j) 0 + 2*r + (j+1)^2 + 1 <
      latticeDist (c (j+1)) 0 := hpR _
  have hmono : StrictMono (fun j => latticeDist (c j) 0) :=
    strictMono_nat_of_lt_succ fun j => by have := hstep j; omega
  have hdisj {i j : ℕ} (hij : i < j) :
      Disjoint (largeCubeFinset (c i) r : Set (Site d)) (largeCubeFinset (c j) r : Set (Site d)) := by
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hi := (mem_largeCubeFinset_iff_latticeDist (c i) r x).mp hxi
    have hj := (mem_largeCubeFinset_iff_latticeDist (c j) r x).mp hxj
    have ht₁ := latticeDist_triangle (c j) x 0
    have ht₂ := latticeDist_triangle x (c i) 0
    rw [latticeDist_comm (c j) x] at ht₁
    have hlt := hstep i
    have hle : latticeDist (c (i+1)) 0 ≤ latticeDist (c j) 0 := hmono.monotone (show i+1 ≤ j by omega)
    omega
  refine ⟨c,hc,fun i j hij => ?_, ?_⟩
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hdisj h
    · exact (hdisj h).symm
  · intro j x hx
    have hfar : j^2 + r ≤ latticeDist (c j) 0 := by
      cases j with
      | zero => have h := hpR (r+1); change r+1 < latticeDist (c 0) 0 at h; omega
      | succ j => have h := hstep j; omega
    have hx' := (mem_largeCubeFinset_iff_latticeDist (c j) r x).mp hx
    have ht := latticeDist_triangle (c j) x 0
    rw [latticeDist_comm (c j) x] at ht
    omega

/-- Functions occupying disjoint finite supports are orthogonal in
the actual lattice Hilbert space. -/
theorem inner_eq_zero_of_disjoint_support {u v : Waves (Site d)} {S T : Set (Site d)}
    (hST : Disjoint S T) (hu : ∀ x ∉ S, u x = 0) (hv : ∀ x ∉ T, v x = 0) :
    inner ℂ u v = 0 := by
  rw [lp.inner_eq_tsum]
  have hz (x : Site d) : inner ℂ (u x) (v x) = 0 := by
    by_cases hx : x ∈ S
    · rw [hv x (fun h => Set.disjoint_left.mp hST hx h), inner_zero_right]
    · rw [hu x hx, inner_zero_left]
  exact (tsum_congr hz).trans tsum_zero

/-- Infinitely many orthonormal lattice eigenvectors at a fixed
energy give infinite multiplicity, expressed as a cardinal rank. -/
theorem aleph0_le_eigenspace_rank_of_orthonormal (ω : Config d) {energy : ℝ}
    (u : ℕ → Waves (Site d)) (hu : Orthonormal ℂ u)
    (he : ∀ j, H ω (u j) = (energy : ℂ) • u j) :
    Cardinal.aleph0 ≤ Module.rank ℂ
      (eigenspace (H ω).toLinearMap (energy : ℂ)) := by
  let f (j : ℕ) : eigenspace (H ω).toLinearMap (energy : ℂ) :=
    ⟨u j, mem_eigenspace_iff.mpr (he j)⟩
  have hf : Orthonormal ℂ f := ⟨fun j => hu.1 j, fun _ _ hij => hu.2 hij⟩
  exact hf.linearIndependent.aleph0_le_rank

/-- Repeated occurrence at infinitely many centers of any normalized
bounded-radius eigenmode gives disjoint modes and infinite
multiplicity, with supports receding beyond j². -/
theorem exists_disjoint_cube_modes (ω : Config d) {energy : ℝ} {A : Set (Site d)}
    (hA : A.Infinite) (r : ℕ)
    (hmode : ∀ c ∈ A, ∃ u : Waves (Site d), ‖u‖ = 1 ∧
      H ω u = (energy : ℂ) • u ∧ ∀ x ∉ largeCubeFinset c r, u x = 0) :
    ∃ c : ℕ → Site d, ∃ u : ℕ → Waves (Site d),
      (∀ j, c j ∈ A) ∧ Orthonormal ℂ u ∧ (∀ j, H ω (u j) = (energy : ℂ) • u j) ∧
      (∀ j x, x ∉ largeCubeFinset (c j) r → u j x = 0) ∧
      (∀ j x, x ∈ largeCubeFinset (c j) r → j^2 ≤ latticeDist x 0) ∧
      Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace (H ω).toLinearMap (energy : ℂ)) := by
  obtain ⟨c, hc, hdisj, hfar⟩ := exists_disjoint_largeCubes hA r
  choose u hun hue hus using fun j => hmode (c j) (hc j)
  have horth : Orthonormal ℂ u := ⟨hun, fun i j hij =>
    inner_eq_zero_of_disjoint_support (hdisj hij) (hus i) (hus j)⟩
  exact ⟨c,u,hc,horth,hue,hus,hfar,aleph0_le_eigenspace_rank_of_orthonormal ω u horth hue⟩

/-- The translated zero-based cube lies in the radius-n centered
box, a uniform bound for disjoint-mode selection. -/
theorem cubeEmbedding_mem_largeCube (base : Site d) (x : CubeIndex d n) :
    cubeEmbedding base x ∈ largeCubeFinset base n := by
  rw [mem_largeCubeFinset]
  intro i
  rw [cubeEmbedding_apply]
  have h := (x i).isLt
  omega

/-- Infinitely many occurrences of the isolated cube pattern give
infinite multiplicity of its chosen ground energy. -/
theorem isolatedCube_infinite_multiplicity (ω : Config d) (n : ℕ)
    (hA : {c : Site d | IsolatedCubePattern ω c n}.Infinite)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n)) (hnorm : ‖v‖ = 1)
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace (H ω).toLinearMap (energy : ℂ)) := by
  obtain ⟨_,_,_,_,_,_,_,hrank⟩ := exists_disjoint_cube_modes ω hA n (energy := energy) (fun c hc => by
    obtain ⟨u,hn,he,hu⟩ := (show IsolatedCubePattern ω c n from hc).exists_eigenvector v hnorm hv
    refine ⟨u,hn,he,fun x hx => hu x ?_⟩
    rintro ⟨i,rfl⟩
    exact hx (cubeEmbedding_mem_largeCube c i))
  exact hrank

/-- Infinitely many occurrences of the attached reflected pair give
infinite multiplicity of the same chosen ground energy. The center
set may in particular be restricted to the infinite component. -/
theorem reflectedCube_infinite_multiplicity (ω : Config d) (n : ℕ) (hn : 0 < n) (axis : Fin d)
    {A : Set (Site d)} (hA : A.Infinite)
    (hpattern : ∀ c ∈ A, ReflectedCubePattern ω c axis n hn)
    {energy : ℝ} (v : EuclideanSpace ℝ (CubeIndex d n)) (hnorm : ‖v‖ = 1)
    (hv : (cubeHamiltonian d n).toEuclideanLin v = energy • v) :
    Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace (H ω).toLinearMap (energy : ℂ)) := by
  obtain ⟨_,_,_,_,_,_,_,hrank⟩ := exists_disjoint_cube_modes ω hA n (energy := energy) (fun c hc => by
    obtain ⟨u,hnu,he,hu⟩ := (hpattern c hc).exists_eigenvector v hnorm hv
    exact ⟨u,hnu,he,fun x hx => hu x (fun h => hx (reflectedPairSupport_subset_largeCube c axis n h))⟩)
  exact hrank

end QuantumPercolation.Finite
