import QuantumPercolation.Finite.GlueColumn
import QuantumPercolation.Finite.GlueScales
import QuantumPercolation.Finite.CompletionComparison

/-! The larger-box test from the norm gap and the old local
contraction, with the actual star Gram and common spaces. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped InnerProductSpace

variable {d : ℕ}

/-- The deterministic step of Section 7 on the star-box test interface. The same norm-gap
and local-contraction hypotheses apply to each permitted completion
and each energy in the parent test window. -/
theorem boxTest_of_parent_norm_and_contraction
    (Q : Finset (OddSite d)) (b : StarPatterns d) (G : Finset Q)
    (F' : Set Q) {O A O' A' : Set Q} (hOO : O ⊆ O')
    (hAA : A' ⊆ A) (hnew : O' \ O ⊆ A) (hOF : O' ⊆ F')
    {h L R D₀ : ℕ} (hR : D₀ ≤ R) (hhR : D₀ + 2*h ≤ 2*R)
    (z m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hdiam : let dist := fun i j : Q => oddDistance i.val j.val
      ∀ i ∈ F', ∀ j ∈ F', frozenLabel dist F' i = frozenLabel dist F' j → dist i j ≤ D₀)
    (hsmall : Real.exp (Real.sqrt L) * Real.sqrt Q.card *
      (2 * (d : ℝ)) ^ 2 * Real.exp (-m * ((R : ℝ) - 1)) < 1)
    (hcost : 2 * ((G.card : ℝ) + 1) * R + Real.sqrt L ≤ (L : ℝ)^beta)
    (hlocal : ∀ a : Q → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ∈ O', a i = 1) → (∀ i ∉ O', i ∉ A' → a i = 0) →
      ∀ t ∈ testWindow L z, LocalContraction (fun i j : Q => oddDistance i.val j.val)
        G h (oddSquare (starIncidence Q b) a) (commonSpace (gram (starIncidence Q b)) O A) t m)
    (hgap : ∀ a : Q → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ∈ O', a i = 1) → (∀ i ∉ O', i ∉ A' → a i = 0) →
      ∀ t ∈ testWindow L z, ∃ S : Matrix Q Q ℝ,
        IsProjectedInverse (commonSpace (gram (starIncidence Q b)) O' A')
          (t • (1 : Matrix Q Q ℝ) - oddSquare (starIncidence Q b) a) S ∧
        ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.exp (Real.sqrt L)) :
    boxTest Q b O' A' L z m := by
  intro a ha haO haA t ht
  obtain ⟨S, hinv, hnorm⟩ := hgap a ha haO haA t ht
  let B := starIncidence Q b
  let dist := fun i j : Q => oddDistance i.val j.val
  let U := commonSpace (gram B) O A
  let V := commonSpace (gram B) O' A'
  let D := oddSquare B a
  have hD (i j : Q) := oddSquare_entry_bounds B (starIncidence_nonneg Q b) (fun i => (ha i).2) i j
  have hrow (i : Q) : ∑ j, |D i j| ≤ (2 * (d : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ j, gram B i j := Finset.sum_le_sum fun j _ => by
        rw [abs_of_nonneg (hD i j).1]
        exact (hD i j).2
      _ ≤ _ := starGram_row_sum_le Q b i
  have hrange (i j : Q) (h : D i j ≠ 0) : dist i j ≤ 1 := by
    apply cellDist_le_one_of_starGram_ne_zero Q b
    intro hz
    have hzero : D i j = 0 := le_antisymm ((hD i j).2.trans_eq hz) (hD i j).1
    exact h hzero
  have hs : ∀ i j : Q, dist i j = dist j i := fun _ _ => cellDist_comm _ _
  have htri : ∀ i j k : Q, dist i k ≤ dist i j + dist j k := fun _ _ _ => cellDist_triangle _ _ _
  have hp (i j : Q) (h : D₀ < dist i j) : complementaryProjectionMatrix V i j = 0 := by
    apply complementaryProjectionMatrix_eq_zero_of_dist (gram B) dist F' O' A' hOF
      (fun _ => cellDist_self _) hs htri
      (fun _ _ h => cellDist_le_one_of_starGram_ne_zero Q b h) hdiam h
  have hn : Real.exp (Real.sqrt L) * Real.sqrt (Fintype.card Q) *
      (2 * (d : ℝ)) ^ 2 * Real.exp (-m * ((R : ℝ) - 1)) < 1 := by
    simpa only [Fintype.card_coe] using hsmall
  refine ⟨S, hinv, fun i j => ?_⟩
  have hg := projected_column_glue dist hs htri G h R D₀ L hR hhR D S U V
    (commonSpace_le_commonSpace_of_freeze hOO hAA hnew)
    t m ((2 * (d : ℝ)) ^ 2) hm hm' (by positivity) hrow hrange hp
    (hlocal a ha haO haA t ht) hinv hnorm hn j i
  apply hg.trans
  apply Real.exp_le_exp.mpr
  change _ - m * oddDistance i.val j.val ≤ _ - m * oddDistance i.val j.val
  linarith

end QuantumPercolation.Finite
