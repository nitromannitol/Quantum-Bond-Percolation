import QuantumPercolation.LevelInverse
import QuantumPercolation.ParentColumns

/-! A distant entry of a successful test bounds the column of the actual spectral levels. -/
namespace QuantumPercolation
open Matrix Finite
open scoped InnerProductSpace
variable {d : ℕ} {P : Finset (OddSite d)} {b : StarPatterns d}
  {F O A : Set P} {a : P → ℝ} {s D : ℕ} {z m : ℝ}

theorem tested_level_entry (ht : boxTest P b O A s z m)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haA : ∀ i ∉ O, i ∉ A → a i = 0)
    (hd : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    {x j : P} (hfar : D < boxDistance P j x) {S : Finset ℝ} {v : ℝ → EuclideanSpace ℝ P}
    (he : ∀ t, (oddSquare (starIncidence P b) a).toEuclideanLin (v t) = t • v t)
    (hs : ∑ t ∈ S, v t = EuclideanSpace.single x 1) :
    (z ∈ S → v z j = 0) ∧
      |∑ t ∈ S, v t j / (z-t)| ≤ Real.exp ((s:ℝ)^beta - m * boxDistance P j x) := by
  classical
  let B := starIncidence P b
  let K := gram B
  let dist := boxDistance P
  let label := frozenLabel dist F
  have hsym (i j) : dist i j = dist j i := cellDist_comm _ _
  have htri (i j k) : dist i k ≤ dist i j + dist j k := cellDist_triangle _ _ _
  have hr (i j) : K i j ≠ 0 → dist i j ≤ 1 := cellDist_le_one_of_starGram_ne_zero P b
  letI : Finite (FrozenComponent dist F) := inferInstanceAs (Finite (Quotient _))
  letI : Fintype (Option (FrozenComponent dist F)) := Fintype.ofFinite _
  have hsplit := commonSummand_eq_iSup_labels K O A label
    (fun i hi j hj h => frozenLabel_eq_of_dist_le_two (ho hi) (ho hj) ((hr i j h).trans (by decide)))
    (fun i _ j hj k hk hij hik => frozenLabels_agree_of_coupled_to_same_site hsym htri
      (ho hj) (ho hk) (hr i j hij) (hr i k hik))
  have hu := commonSpace_eq_iSup_frozenComponents K dist F O A ho hsym htri hr
  have hj : x ∉ O ∩ {i | label i = label j} := by
    rintro ⟨hx,heq⟩
    have hjF : j ∈ F := by
      by_contra hn
      change frozenLabel dist F x = frozenLabel dist F j at heq
      simp [frozenLabel,ho hx,hn] at heq
    exact hfar.not_ge (hd j hjF x (ho hx) (Eq.symm heq))
  obtain ⟨R,hR,hb⟩ := ht a ha haO haA z
    ⟨sub_le_self _ (Real.exp_pos _).le,le_add_of_nonneg_right (Real.exp_pos _).le⟩
  obtain ⟨h₀,heq⟩ := projected_sum_entry hR he hs fun t ht =>
    projection_level_zero hsplit hu (commonSummand_le_eigenspace_oddSquare B haO haA)
      (oddSquare_isSymmetric B a) he hs ht hj
  exact ⟨h₀,heq.symm ▸ hb j x⟩

end QuantumPercolation
