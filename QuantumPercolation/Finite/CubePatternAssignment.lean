import QuantumPercolation.Finite.CubeBondLocality

/-! Interpret exact assignments of the incident unoriented bonds as
the cube patterns used by the eigenfunction construction. -/

namespace QuantumPercolation.Finite

open LatticeProb

variable {d n : ℕ}

/-- If the touched bonds are assigned according to a symmetric edge
predicate, open adjacency there is precisely lattice adjacency and
that predicate. -/
theorem openGraph_adj_iff_of_incident_assignment (ω : Config d)
    (S : Set (Site d)) (P : Site d → Site d → Prop)
    (hsym : ∀ x y, P x y ↔ P y x)
    (h : ∀ x (i : Fin d), x ∈ S ∨ x + unit i ∈ S →
      (ω (x,i) = true ↔ P x (x + unit i)))
    {x y : Site d} (hxy : x ∈ S ∨ y ∈ S) :
    (openGraph ω).Adj x y ↔ (lattice d).Adj x y ∧ P x y := by
  constructor
  · intro ho
    refine ⟨lattice_adj_of_openGraph_adj ho, ?_⟩
    obtain ⟨i, ⟨hey, hb⟩ | ⟨hex, hb⟩⟩ := ho
    · have hm : x ∈ S ∨ x + unit i ∈ S := hey ▸ hxy
      exact hey ▸ (h x i hm).mp hb
    · have hm : y ∈ S ∨ y + unit i ∈ S := hex ▸ hxy.symm
      exact (hsym y x).mp (hex ▸ (h y i hm).mp hb)
  · rintro ⟨⟨i, hey | hex⟩, hp⟩
    · exact ⟨i, Or.inl ⟨hey, (h x i (hey ▸ hxy)).mpr (hey ▸ hp)⟩⟩
    · exact ⟨i, Or.inr ⟨hex, (h y i (hex ▸ hxy.symm)).mpr
        (hex ▸ (hsym x y).mp hp)⟩⟩

/-- Opening every internal bond and closing every outgoing bond gives
the isolated cube pattern. -/
theorem isolatedCubePattern_of_assignment (ω : Config d) (base : Site d) (n : ℕ)
    (h : let S := Set.range (cubeEmbedding base : CubeIndex d n ↪ Site d)
      ∀ x (i : Fin d), x ∈ S ∨ x+unit i ∈ S →
        (ω (x,i) = true ↔ x ∈ S ∧ x + unit i ∈ S)) :
    IsolatedCubePattern ω base n := by
  let e : CubeIndex d n ↪ Site d := cubeEmbedding base
  let S := Set.range e
  have he {x y : Site d} (hy : x ∈ S ∨ y ∈ S) :=
    openGraph_adj_iff_of_incident_assignment ω S (fun x y => x∈S ∧ y∈S)
      (fun _ _ => and_comm) h hy
  refine ⟨?_, ?_⟩
  · intro i j hlat
    exact (he (Or.inl ⟨i,rfl⟩)).mpr ⟨hlat, ⟨i,rfl⟩, ⟨j,rfl⟩⟩
  · intro x hx i ho
    exact hx ((he (Or.inr ⟨i,rfl⟩)).mp ho).2.1

/-- The allowed edges meeting a pair of disjoint cubes: their internal
edges and the two attachments to the same exterior vertex. -/
def pairAllowedEdge (S₁ S₂ : Set (Site d)) (c p q x y : Site d) : Prop :=
  (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂) ∨
    (x = c ∧ (y = p ∨ y = q)) ∨ (y = c ∧ (x = p ∨ x = q))

theorem pairAllowedEdge_symm (S₁ S₂ : Set (Site d)) (c p q x y : Site d) :
    pairAllowedEdge S₁ S₂ c p q x y ↔ pairAllowedEdge S₁ S₂ c p q y x := by
  unfold pairAllowedEdge
  tauto

theorem pairAllowedEdge_swap_cubes (S₁ S₂ : Set (Site d)) (c p q x y : Site d) :
    pairAllowedEdge S₁ S₂ c p q x y ↔ pairAllowedEdge S₂ S₁ c q p x y := by
  unfold pairAllowedEdge
  tauto

private theorem pairAllowedEdge_outside_first {S₁ S₂ : Set (Site d)} {c p q x y : Site d}
    (hd : Disjoint S₁ S₂) (hc : c ∉ S₁) (hq : q ∈ S₂)
    (hx : x ∉ S₁) (hy : y ∈ S₁) :
    pairAllowedEdge S₁ S₂ c p q x y ↔ x = c ∧ y = p := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨hxc, hyp | hyq⟩ | ⟨hyc, _⟩)
    · exact False.elim (hx h)
    · exact False.elim (Set.disjoint_left.mp hd hy h)
    · exact ⟨hxc, hyp⟩
    · exact False.elim (Set.disjoint_left.mp hd hy (hyq.symm ▸ hq))
    · exact False.elim (hc (hyc ▸ hy))
  · rintro ⟨hxc, hyp⟩
    exact Or.inr (Or.inr (Or.inl ⟨hxc, Or.inl hyp⟩))

/-- The actual prescribed internal and connector bond assignment
produces the reflected-pair pattern. No conditions are needed on
bonds that do not touch the cubes. -/
theorem reflectedCubePattern_of_assignment (ω : Config d) (c : Site d) (axis : Fin d)
    (n : ℕ) (hn : 0 < n)
    (h : let S₁ := Set.range (positiveCube c axis : CubeIndex d n ↪ Site d)
      let S₂ := Set.range (reflectedCube c axis : CubeIndex d n ↪ Site d)
      ∀ x (i : Fin d), x ∈ S₁ ∪ S₂ ∨ x+unit i ∈ S₁ ∪ S₂ →
        (ω (x,i) = true ↔ pairAllowedEdge S₁ S₂ c (c+unit axis) (c-unit axis) x (x+unit i))) :
    ReflectedCubePattern ω c axis n hn := by
  let e₁ : CubeIndex d n ↪ Site d := positiveCube c axis
  let e₂ : CubeIndex d n ↪ Site d := reflectedCube c axis
  let S₁ := Set.range e₁
  let S₂ := Set.range e₂
  have hd : Disjoint S₁ S₂ := positiveCube_disjoint_reflectedCube c axis
  have hp : c+unit axis ∈ S₁ := ⟨cubeCorner d n hn, positiveCube_corner c axis hn⟩
  have hq : c-unit axis ∈ S₂ := ⟨cubeCorner d n hn, reflectedCube_corner c axis hn⟩
  have he {x y : Site d} (hy : x ∈ S₁ ∪ S₂ ∨ y ∈ S₁ ∪ S₂) :=
    openGraph_adj_iff_of_incident_assignment ω (S₁ ∪ S₂)
      (pairAllowedEdge S₁ S₂ c (c+unit axis) (c-unit axis))
      (pairAllowedEdge_symm S₁ S₂ c (c+unit axis) (c-unit axis)) h hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hlat
    exact (he (Or.inl (Or.inl ⟨i,rfl⟩))).mpr ⟨hlat, Or.inl ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩⟩
  · intro i j hlat
    exact (he (Or.inl (Or.inr ⟨i,rfl⟩))).mpr ⟨hlat, Or.inr (Or.inl ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩)⟩
  · intro x hx i
    have hout := pairAllowedEdge_outside_first (p := c + unit axis) hd (not_mem_positiveCube c axis) hq hx
      (show e₁ i ∈ S₁ from ⟨i,rfl⟩)
    constructor
    · intro ho
      obtain ⟨hxc, hpi⟩ := hout.mp ((he (Or.inr (Or.inl ⟨i,rfl⟩))).mp ho).2
      exact ⟨hxc, e₁.injective (hpi.trans (positiveCube_corner c axis hn).symm)⟩
    · rintro ⟨hxc, hik⟩
      subst x
      subst i
      have hc : e₁ (cubeCorner d n hn) = c+unit axis := positiveCube_corner c axis hn
      exact (he (Or.inr (Or.inl ⟨_,rfl⟩))).mpr ⟨⟨axis, Or.inl hc⟩, hout.mpr ⟨rfl,hc⟩⟩
  · intro x hx i
    have hout := pairAllowedEdge_outside_first (p := c - unit axis) hd.symm (not_mem_reflectedCube c axis) hp hx
      (show e₂ i ∈ S₂ from ⟨i,rfl⟩)
    have hswap := pairAllowedEdge_swap_cubes S₁ S₂ c (c+unit axis) (c-unit axis) x (e₂ i)
    constructor
    · intro ho
      obtain ⟨hxc, hqi⟩ := hout.mp (hswap.mp ((he (Or.inr (Or.inr ⟨i,rfl⟩))).mp ho).2)
      exact ⟨hxc, e₂.injective (hqi.trans (reflectedCube_corner c axis hn).symm)⟩
    · rintro ⟨hxc, hik⟩
      subst x
      subst i
      have hc : e₂ (cubeCorner d n hn) = c-unit axis := reflectedCube_corner c axis hn
      exact (he (Or.inr (Or.inr ⟨_,rfl⟩))).mpr ⟨⟨axis, Or.inr (sub_eq_iff_eq_add.mp hc.symm)⟩,
        hswap.mpr (hout.mpr ⟨rfl,hc⟩)⟩

end QuantumPercolation.Finite
