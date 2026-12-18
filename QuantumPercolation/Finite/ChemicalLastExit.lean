import QuantumPercolation.Finite.CubeSlowMode
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! The deterministic last-exit estimate converting lattice distance to
chemical distance in Theorem 1.2(i). -/
namespace QuantumPercolation.Finite
open LatticeProb SimpleGraph
noncomputable section
variable {d : ℕ}

/-- Every open bond is a step of sup distance at most one. -/
theorem latticeDist_le_one_of_openAdj {ω : Config d} {x y : Site d}
    (h : (openGraph ω).Adj x y) : latticeDist x y ≤ 1 := by
  obtain ⟨i,hi | hi⟩ := h
  · obtain ⟨rfl,_⟩ := hi
    rw [latticeDist_le_iff]
    intro j
    simp only [Pi.add_apply, unit, Pi.single_apply]
    split <;> omega
  · obtain ⟨rfl,_⟩ := hi
    rw [latticeDist_comm, latticeDist_le_iff]
    intro j
    simp only [Pi.add_apply, unit, Pi.single_apply]
    split <;> omega

/-- Each lattice displacement is bounded by the length of an open walk. -/
theorem latticeDist_le_openWalk_length (ω : Config d) {x y : Site d}
    (p : (openGraph ω).Walk x y) : latticeDist x y ≤ p.length := by
  induction p with
  | nil => simp [latticeDist]
  | @cons x z y h p ih =>
    calc
      _ ≤ latticeDist x z + latticeDist z y := latticeDist_triangle _ _ _
      _ ≤ 1 + p.length := Nat.add_le_add (latticeDist_le_one_of_openAdj h) ih
      _ = _ := by simp [Nat.add_comm]

/-- In a connected pair the chemical distance dominates the sup-metric
lattice distance. -/
theorem latticeDist_le_chemicalDist (ω : Config d) {x y : Site d}
    (hy : y ∈ cluster ω x) : latticeDist x y ≤ chemicalDist ω x y := by
  have h : (openGraph ω).Reachable x y := hy
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  exact (latticeDist_le_openWalk_length ω p).trans_eq hp

/-- A shortest walk's prefix has length equal to the graph distance to its
last vertex. -/
theorem chemicalDist_getVert_eq {ω : Config d} {x y : Site d}
    (p : (openGraph ω).Walk x y) (hp : p.length = chemicalDist ω x y)
    {k : ℕ} (hk : k ≤ p.length) : chemicalDist ω x (p.getVert k) = k := by
  have h₁ := (openGraph ω).dist_le (p.take k)
  have h₂ := (openGraph ω).dist_le (p.drop k)
  have ht := (p.take k).reachable.dist_triangle_left y
  rw [Walk.take_length, inf_eq_left.mpr hk] at h₁
  rw [Walk.drop_length] at h₂
  unfold chemicalDist at hp ⊢
  omega

/-- Distinct remaining vertices of a simple path fit in the finite cube,
so the remaining number of steps is bounded by its cardinality. -/
theorem walk_tail_length_le_cube_card {ω : Config d} {x y a : Site d}
    (p : (openGraph ω).Walk x y) (hp : p.IsPath) (M k : ℕ)
    (ht : ∀ i, k < i → i ≤ p.length → latticeDist a (p.getVert i) ≤ M) :
    p.length-k ≤ (2*M+1)^d := by
  have hcard : (Finset.Icc (k+1) p.length).card ≤ (largeCubeFinset a M).card := by
    apply Finset.card_le_card_of_injOn p.getVert
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      apply (mem_largeCubeFinset_iff_latticeDist a M _).mpr
      rw [latticeDist_comm]
      exact ht i (by omega) hi'.2
    · intro i hi j hj he
      exact hp.getVert_injOn (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hj).2 he
  rw [card_largeCubeFinset, Nat.card_Icc] at hcard
  omega

/-- Assuming all connected sites beyond radius M already obey the linear
bound, every connected site satisfies the paper's additive-offset bound. -/
theorem chemicalDist_le_last_exit (ω : Config d) (x : Site d) {A : ℝ}
    (hA : 0 ≤ A) (M : ℕ)
    (hfar : ∀ y ∈ cluster ω x, M < latticeDist x y →
      (chemicalDist ω x y : ℝ) ≤ A * latticeDist x y)
    {y : Site d} (hy : y ∈ cluster ω x) :
    (chemicalDist ω x y : ℝ) ≤ A * latticeDist x y +
      (A * ((M:ℝ)+1) + ((2*M+1)^d : ℕ)) := by
  classical
  by_cases hxy : M < latticeDist x y
  · exact (hfar y hy hxy).trans (le_add_of_nonneg_right (by positivity))
  have hy' : (openGraph ω).Reachable x y := hy
  obtain ⟨p,hp,hp'⟩ := hy'.exists_path_of_dist
  change p.length = chemicalDist ω x y at hp'
  let E := (Finset.range (p.length+1)).filter (fun i => M < latticeDist x (p.getVert i))
  by_cases he : E.Nonempty
  · let k := E.max' he
    have hk := E.max'_mem he
    have hk' : k ≤ p.length ∧ M < latticeDist x (p.getVert k) := by
      have h := Finset.mem_filter.mp hk
      have hklen : k < p.length+1 := Finset.mem_range.mp h.1
      exact ⟨by omega,h.2⟩
    have hlast (i : ℕ) (hki : k < i) (hi : i ≤ p.length) :
        latticeDist x (p.getVert i) ≤ M := by
      by_contra! h
      have hiE : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
      exact (not_le_of_gt hki) (E.le_max' i hiE)
    have hklt : k < p.length := by
      by_contra! hn
      have h := hk'.2
      rw [show k = p.length by omega, p.getVert_length] at h
      exact hxy h
    have hstep := latticeDist_le_one_of_openAdj (p.adj_getVert_succ hklt)
    have hrad := hlast (k+1) (by omega) (by omega)
    have htri := latticeDist_triangle x (p.getVert (k+1)) (p.getVert k)
    rw [latticeDist_comm (p.getVert (k+1)) (p.getVert k)] at htri
    have hr : latticeDist x (p.getVert k) = M+1 := by omega
    have hpre := hfar (p.getVert k) (p.take k).reachable hk'.2
    rw [chemicalDist_getVert_eq p hp' hk'.1,hr,Nat.cast_add,Nat.cast_one] at hpre
    have htail := walk_tail_length_le_cube_card p hp M k hlast
    have hbound : (p.length:ℝ) ≤ A*((M:ℝ)+1)+((2*M+1)^d:ℕ) := by
      have hs : (p.length:ℝ) = (k:ℝ) + ((p.length-k:ℕ):ℝ) := by
        exact_mod_cast (show p.length = k + (p.length-k) by omega)
      rw [hs]
      exact add_le_add hpre (by exact_mod_cast htail)
    rw [← hp']
    exact hbound.trans (le_add_of_nonneg_left (by positivity))
  · have hinside (i : ℕ) (_ : 0 < i) (hi : i ≤ p.length) : latticeDist x (p.getVert i) ≤ M := by
      by_contra! h
      exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩⟩
    have htail := walk_tail_length_le_cube_card p hp M 0 hinside
    rw [Nat.sub_zero] at htail
    rw [← hp']
    have hle : (p.length:ℝ) ≤ ((2*M+1)^d:ℕ) := by exact_mod_cast htail
    have h₁ : 0 ≤ A * latticeDist x y := by positivity
    have h₂ : 0 ≤ A * ((M:ℝ)+1) := by positivity
    linarith

end
end QuantumPercolation.Finite
