import QuantumPercolation.ScaleTest

/-! Distance in the cell metric from an odd site to a nonempty finite
exceptional set. -/

namespace QuantumPercolation.Finite

variable {d : ℕ}

/-- The radius used to order sites in a nonempty exceptional-site
configuration. -/
noncomputable def oddDistanceTo (G : Finset (OddSite d)) (hG : G.Nonempty)
    (i : OddSite d) : ℕ :=
  (G.image (oddDistance i)).min' (hG.image _)

theorem oddDistanceTo_le {G : Finset (OddSite d)} (hG : G.Nonempty)
    (i : OddSite d) {g : OddSite d} (hg : g ∈ G) :
    oddDistanceTo G hG i ≤ oddDistance i g :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩)

theorem exists_oddDistanceTo_eq {G : Finset (OddSite d)} (hG : G.Nonempty) (i : OddSite d) :
    ∃ g ∈ G, oddDistance i g = oddDistanceTo G hG i :=
  Finset.mem_image.mp (Finset.min'_mem (G.image (oddDistance i)) (hG.image _))

/-- Distance to the exceptional set is 1-Lipschitz in the cell metric,
in particular on the support of the Gram matrix. -/
theorem oddDistanceTo_le_add {G : Finset (OddSite d)} (hG : G.Nonempty)
    (i j : OddSite d) : oddDistanceTo G hG i ≤ oddDistanceTo G hG j + oddDistance i j := by
  obtain ⟨g, hg, he⟩ := exists_oddDistanceTo_eq hG j
  have htri : oddDistance i g ≤ oddDistance i j + oddDistance j g :=
    cellDist_triangle _ _ _
  exact (oddDistanceTo_le hG i hg).trans (by omega)

theorem oddDistanceTo_le_add_one_of_starGram_ne_zero (Q : Finset (OddSite d))
    (b : StarPatterns d) {G : Finset (OddSite d)} (hG : G.Nonempty)
    {i j : Q} (h : gram (starIncidence Q b) i j ≠ 0) :
    oddDistanceTo G hG i.val ≤ oddDistanceTo G hG j.val + 1 :=
  (oddDistanceTo_le_add hG i.val j.val).trans
    (Nat.add_le_add_left (cellDist_le_one_of_starGram_ne_zero Q b h) _)

end QuantumPercolation.Finite
