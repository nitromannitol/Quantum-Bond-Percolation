import QuantumPercolation.Finite.CubeBoundary

/-! Rerouting access to infinity after prescribing the reflected pair. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n : ℕ}

/-- Every site of the two cubes is strictly inside the surrounding
large cube. -/
theorem largeCubeBoundary_disjoint_pairSupport (c : Site d) (axis : Fin d) (n : ℕ)
    {x : Site d} (hx : x ∈ largeCubeBoundary c (n+1)) :
    x ∉ reflectedPairSupport c axis n := by
  intro hpair
  have hm := reflectedPairSupport_subset_largeCube c axis n hpair
  obtain ⟨i, h | h⟩ := hx.2
  · have hb := (mem_largeCubeFinset c n x).mp hm i
    omega
  · have hb := (mem_largeCubeFinset c n x).mp hm i
    omega

/-- Off the reflection axis, both small cubes have nonnegative
coordinates relative to the attachment center. -/
theorem pairSupport_coordinate_ge (c : Site d) (axis j : Fin d) (n : ℕ)
    (hj : j ≠ axis) {x : Site d} (hx : x ∈ reflectedPairSupport c axis n) :
    c j ≤ x j := by
  rcases hx with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · rw [positiveCube, cubeEmbedding_apply]
    simp [unit, hj]
  · change c j ≤ c j + reflectAxis axis (unit axis + cubeSite a) j
    simp [reflectAxis, cubeSite, unit, hj]

theorem center_not_pairSupport (c : Site d) (axis : Fin d) (n : ℕ) :
    c ∉ reflectedPairSupport c axis n :=
  fun h => h.elim (not_mem_positiveCube c axis) (not_mem_reflectedCube c axis)

/-- Along a second axis in the negative direction, the attachment
vertex is connected to the surrounding inner boundary. -/
theorem prescribeReflectedPair_reachable_anchor (ω : Config d) (c : Site d)
    (axis j : Fin d) (hj : j ≠ axis) (n : ℕ) :
    (openGraph (prescribeReflectedPair ω c axis n)).Reachable c
      (boundaryAnchor c (n+1) j) := by
  let G := openGraph (prescribeReflectedPair ω c axis n)
  have hseg := coordinate_segment_reachable G c j (c j - ((n+1 : ℕ) : ℤ)) (c j) (fun t ht₁ ht₂ => by
    have hmin : c j - ((n+1 : ℕ) : ℤ) ≤ c j := by omega
    rw [min_eq_left hmin] at ht₁
    rw [max_eq_right hmin] at ht₂
    let x := Function.update c j t
    let y := Function.update c j (t+1)
    have hx : x ∈ largeCubeFinset c (n+1) :=
      update_mem_largeCube c (center_mem_largeCubeFinset c _) j ⟨ht₁,by omega⟩
    have hy : y ∈ largeCubeFinset c (n+1) :=
      update_mem_largeCube c (center_mem_largeCubeFinset c _) j ⟨by omega,by omega⟩
    have hxs : x ∉ reflectedPairSupport c axis n := by
      intro hs
      have hcoord := pairSupport_coordinate_ge c axis j n hj hs
      change c j ≤ Function.update c j t j at hcoord
      rw [Function.update_self] at hcoord
      omega
    have hys : y ∉ reflectedPairSupport c axis n := by
      by_cases h : t+1 = c j
      · simpa [y,h] using center_not_pairSupport c axis n
      · intro hs
        have hcoord := pairSupport_coordinate_ge c axis j n hj hs
        change c j ≤ Function.update c j (t+1) j at hcoord
        rw [Function.update_self] at hcoord
        omega
    exact prescribeReflectedPair_clear_adj ω c axis n hx hy hxs hys (lattice_adj_update_succ c j t))
  have he : Function.update c j (c j) = c := by simp
  rw [he] at hseg
  exact hseg.symm

/-- Every inner boundary vertex remains reachable from the attachment
vertex in the new configuration. -/
theorem prescribeReflectedPair_reachable_boundary (hd : 2 ≤ d) (ω : Config d)
    (c : Site d) (axis : Fin d) (n : ℕ) {x : Site d}
    (hx : x ∈ largeCubeBoundary c (n+1)) :
    (openGraph (prescribeReflectedPair ω c axis n)).Reachable c x := by
  let j : Fin d := ⟨if axis.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hj : j ≠ axis := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [j] at hv
    split_ifs at hv <;> omega
  let G := openGraph (prescribeReflectedPair ω c axis n)
  have hopen (a : Site d) (ha : a ∈ largeCubeBoundary c (n+1))
      (b : Site d) (hb : b ∈ largeCubeBoundary c (n+1)) (hlab : (lattice d).Adj a b) :
      G.Adj a b := prescribeReflectedPair_clear_adj ω c axis n ha.1 hb.1
    (largeCubeBoundary_disjoint_pairSupport c axis n ha)
    (largeCubeBoundary_disjoint_pairSupport c axis n hb) hlab
  exact (prescribeReflectedPair_reachable_anchor ω c axis j hj n).trans
    (boundary_reachable_anchor G c hd hopen j hx).symm

section GraphRerouting

variable {α : Type}

/-- Rerouting through an interior boundary preserves all exterior
vertices reachable from the distinguished interior center. -/
theorem exterior_reachable_of_boundary (G G' : SimpleGraph α) (S : Set α) (c : α)
    (hc : c ∈ S)
    (hboundary : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → G'.Reachable c x)
    (hretained : ∀ x y, x ∉ S ∨ y ∉ S → G.Adj x y → G'.Adj x y)
    {x : α} (hx : x ∉ S) (hconn : G.Reachable c x) : G'.Reachable c x := by
  have haux (y z : α) (w : G.Walk y z) : z = c → y ∉ S → G'.Reachable c y := by
    induction w with
    | nil => intro he h; exact False.elim (h (he.symm ▸ hc))
    | @cons y z _ hadj w ih =>
      intro hzc hy
      have he := hretained y z (Or.inl hy) hadj
      by_cases hz : z ∈ S
      · exact (hboundary z hz y hy hadj.symm).trans he.symm.reachable
      · exact (ih hzc hz).trans he.symm.reachable
  obtain ⟨w⟩ := hconn
  exact haux x c w.reverse rfl hx

end GraphRerouting

/-- The actual prescribed pair leaves every originally reachable
exterior vertex connected to the attachment vertex. -/
theorem prescribeReflectedPair_exterior_reachable (hd : 2 ≤ d) (ω : Config d)
    (c : Site d) (axis : Fin d) (n : ℕ)
    {x : Site d} (hx : x ∉ largeCubeFinset c (n+1))
    (hconn : (openGraph ω).Reachable c x) :
    (openGraph (prescribeReflectedPair ω c axis n)).Reachable c x :=
  exterior_reachable_of_boundary (openGraph ω) (openGraph (prescribeReflectedPair ω c axis n))
    (largeCubeFinset c (n+1) : Set (Site d)) c (center_mem_largeCubeFinset c _)
    (fun _ hx _ hy hadj => prescribeReflectedPair_reachable_boundary hd ω c axis n
      (largeCubeBoundary_of_exit c hx hy (lattice_adj_of_openGraph_adj hadj)))
    (fun _ _ h hadj => prescribeReflectedPair_adj_of_outside ω c axis n h hadj)
    hx hconn

/-- Imposing the finite reflected-pair pattern preserves every
infinite attachment component. -/
theorem prescribeReflectedPair_preserves_infinite (hd : 2 ≤ d) (ω : Config d)
    (c : Site d) (axis : Fin d) (n : ℕ) (hinf : (cluster ω c).Infinite) :
    (cluster (prescribeReflectedPair ω c axis n) c).Infinite := by
  have hext : (cluster ω c \ (largeCubeFinset c (n+1) : Set (Site d))).Infinite :=
    hinf.sdiff (largeCubeFinset c (n+1)).finite_toSet
  apply hext.mono
  rintro x ⟨hconn,hx⟩
  exact prescribeReflectedPair_exterior_reachable hd ω c axis n hx hconn

end QuantumPercolation.Finite
