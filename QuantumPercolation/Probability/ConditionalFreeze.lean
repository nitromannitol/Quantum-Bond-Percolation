import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The site selection rule and its locality in Section 4.2. -/

namespace QuantumPercolation

variable {ι : Type*}

/-- Sites in the full radius-L neighborhood of the parent, including
sites outside the parent itself. -/
def parentNeighborhood (δ : ι → ι → ℕ) (L : ℕ) (parent : Set ι) : Set ι :=
  {x | ∃ y ∈ parent, δ y x ≤ L}

/-- Apply the site selection before observing the new activation bits.
The cap uses extended cardinality so it also excludes infinite sets. -/
def nextFrozen (δ : ι → ι → ℕ) (L r B : ℕ) (bad old : Set ι) : Set ι :=
  old ∪ {y | ∃ x ∈ bad, (bad ∩ {z | δ x z ≤ L}).encard ≤ B ∧ δ x y ≤ r}

/-- Readiness implies that the ball of every exceptional site inside
the parent is included in the next frozen set. -/
theorem ball_subset_nextFrozen_of_ready (δ : ι → ι → ℕ) (L r B : ℕ)
    (bad old parent : Set ι) (hready : (bad ∩ parentNeighborhood δ L parent).encard ≤ B)
    {x : ι} (hbad : x ∈ bad) (hx : x ∈ parent) :
    {y | δ x y ≤ r} ⊆ nextFrozen δ L r B bad old := by
  intro y hy
  refine Or.inr ⟨x, hbad, ?_, hy⟩
  refine (Set.encard_mono ?_).trans hready
  exact fun z hz => ⟨hz.1, x, hx, hz.2⟩

/-- Deciding whether a site is selected only needs the bad-set pattern
within radius r+L and the old membership at that site. -/
theorem mem_nextFrozen_congr (δ : ι → ι → ℕ) (L r B : ℕ)
    (hsym : ∀ x y, δ x y = δ y x)
    (htriangle : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {bad₁ bad₂ old₁ old₂ : Set ι} (y : ι)
    (hold : y ∈ old₁ ↔ y ∈ old₂)
    (hbad : ∀ z, δ y z ≤ r + L → (z ∈ bad₁ ↔ z ∈ bad₂)) :
    y ∈ nextFrozen δ L r B bad₁ old₁ ↔ y ∈ nextFrozen δ L r B bad₂ old₂ := by
  have hc (x : ι) (hx : δ x y ≤ r) : x ∈ bad₁ ↔ x ∈ bad₂ := by
    apply hbad
    rw [hsym y x]
    exact hx.trans (Nat.le_add_right _ _)
  have hball (x : ι) (hx : δ x y ≤ r) :
      bad₁ ∩ {z | δ x z ≤ L} = bad₂ ∩ {z | δ x z ≤ L} := by
    ext z
    change (z ∈ bad₁ ∧ δ x z ≤ L) ↔ (z ∈ bad₂ ∧ δ x z ≤ L)
    by_cases hz : δ x z ≤ L
    · have h := htriangle y x z
      rw [hsym y x] at h
      simp only [hz, and_true, hbad z (h.trans (Nat.add_le_add hx hz))]
    · simp [hz]
  constructor
  · rintro (ho | ⟨x, hx, hcap, hxy⟩)
    · exact Or.inl (hold.mp ho)
    · exact Or.inr ⟨x, (hc x hxy).mp hx, hball x hxy ▸ hcap, hxy⟩
  · rintro (ho | ⟨x, hx, hcap, hxy⟩)
    · exact Or.inl (hold.mpr ho)
    · exact Or.inr ⟨x, (hc x hxy).mpr hx, (hball x hxy).symm ▸ hcap, hxy⟩

private theorem walk_dist_le_mul {G : SimpleGraph ι} (δ : ι → ι → ℕ) (b : ℕ)
    (hdiag : ∀ x, δ x x = 0) (htriangle : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hstep : ∀ ⦃x y⦄, G.Adj x y → δ x y ≤ b)
    {x y : ι} (w : G.Walk x y) : δ x y ≤ w.length * b := by
  induction w with
  | nil => simp [hdiag]
  | @cons a c z hac _ ih =>
    exact (htriangle a c z).trans (by
      rw [SimpleGraph.Walk.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (hstep hac))

/-- An admissible chain of centers has a loop-erased path of fewer than
B links. Otherwise its first B+1 distinct centers all lie in the first
center's radius-L ball, exceeding the local cap. -/
theorem frozen_center_dist_le {G : SimpleGraph ι} (δ : ι → ι → ℕ) {L b B : ℕ}
    (hdiag : ∀ x, δ x x = 0) (htriangle : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hstep : ∀ ⦃x y⦄, G.Adj x y → δ x y ≤ b) (hsize : B * b ≤ L)
    {bad : Set ι} {x y : ι} (chain : G.Walk x y) (hbad : ∀ a ∈ chain.support, a ∈ bad)
    (hcap : (bad ∩ {z | δ x z ≤ L}).encard ≤ B) :
    δ x y ≤ B * b := by
  classical
  let p := chain.bypass
  have hp : p.IsPath := chain.bypass_isPath
  have hlen : p.length < B := by
    by_contra! hl
    let q := p.take B
    have hql : q.length = B := by rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr hl]
    have hqp : q.IsPath := hp.take B
    have hqsub : (↑q.support.toFinset : Set ι) ⊆ bad ∩ {z | δ x z ≤ L} := by
      intro z hz
      have hzq : z ∈ q.support := List.mem_toFinset.mp hz
      have hzp : z ∈ p.support := by
        have hpre := List.take_prefix (B + 1) p.support
        exact hpre.subset (by simpa only [q, SimpleGraph.Walk.support_take] using hzq)
      refine ⟨hbad z (chain.support_bypass_subset_support hzp), ?_⟩
      obtain ⟨j, heq, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzq
      change δ x z ≤ L
      rw [← heq]
      exact (walk_dist_le_mul δ b hdiag htriangle hstep (q.take j)).trans (by
        rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr hj]
        rw [hql] at hj
        exact (Nat.mul_le_mul_right b hj).trans hsize)
    have hc := (Set.encard_mono hqsub).trans hcap
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hqp.support_nodup,
      SimpleGraph.Walk.length_support, hql] at hc
    exact (Nat.not_succ_le_self B) (by exact_mod_cast hc)
  exact (walk_dist_le_mul δ b hdiag htriangle hstep p).trans (Nat.mul_le_mul_right b hlen.le)

/-- Including the ends of a chain, each within one link length of its first
or last center, gives the bound `(B+2)b` in Section 4.3. -/
theorem frozen_chain_end_dist_le {G : SimpleGraph ι} (δ : ι → ι → ℕ) {L b B : ℕ}
    (hdiag : ∀ x, δ x x = 0) (htriangle : ∀ x y z, δ x z ≤ δ x y + δ y z)
    (hstep : ∀ ⦃x y⦄, G.Adj x y → δ x y ≤ b) (hsize : B * b ≤ L)
    {bad : Set ι} {x y a z : ι} (chain : G.Walk x y) (hbad : ∀ v ∈ chain.support, v ∈ bad)
    (hcap : (bad ∩ {v | δ x v ≤ L}).encard ≤ B) (ha : δ a x ≤ b) (hz : δ y z ≤ b) :
    δ a z ≤ (B + 2) * b := by
  have h := frozen_center_dist_le δ hdiag htriangle hstep hsize chain hbad hcap
  have ht₁ := htriangle a x z
  have ht₂ := htriangle x y z
  rw [Nat.add_mul, two_mul]
  omega

end QuantumPercolation
