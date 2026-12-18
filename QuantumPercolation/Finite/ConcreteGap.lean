import QuantumPercolation.Finite.ConcreteBlock
import QuantumPercolation.Finite.TestLevels
import QuantumPercolation.Finite.WindowMatrix

/-! Uniform deterministic gap from the two extreme-count tests on
the concrete lattice star incidence. -/

namespace QuantumPercolation.Finite

open Matrix Relation Module.End
open scoped InnerProductSpace

variable {d : ℕ}

/-- The actual two-count spectral confinement with integer separation
at the intermediate frozen-component scale. -/
theorem spectralSubspace_starOddSquare_le_commonSpace_of_counts
    (Q : Finset (OddSite d)) (b : StarPatterns d)
    (F R : Set (CellIndex d)) (G : Finset (CellIndex d)) {D ρ : ℕ}
    (hd : 2 ≤ d) (hρ : 4 ≤ ρ) (hD : D ≤ ρ)
    (hG : G.card ≤ ρ ^ 16) (hdiam : ∀ x y : F,
      EqvGen (FrozenStep cellDist F) x y → cellDist x.val y.val ≤ D)
    (hR : ∀ z ∈ R, ∃ g ∈ G, cellDist g z ≤ 1 + ρ ^ 59)
    (O A : Set Q) (hdisj : Disjoint O A)
    (hOF : ∀ i ∈ O, (cellEquiv d).symm i.val ∈ F ∪ R)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    (hwidth : hi - lo ≤ ( (2 * (2 * (d : ℝ)) ^ 2) ^ ((ρ ^ (70 * d) + 1) ^ 2))⁻¹)
    (hcounts : ∀ t ∈ ({lo, hi} : Set ℝ),
      strictCountAbove (evenSquare (starIncidence Q b) (binaryActivation (O ∪ A))) t =
        strictCountAbove (evenSquare (starIncidence Q b) (binaryActivation O)) t)
    {a : Q → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0) :
    spectralSubspace (oddSquare (starIncidence Q b) a).toEuclideanLin (Set.Ioc lo hi) ≤
      commonSpace (gram (starIncidence Q b)) O A := by
  classical
  let label := fun i : Q => frozenLabel cellDist (F ∪ R) ((cellEquiv d).symm i.val)
  have hΓ : 1 ≤ 2 * (2 * (d : ℝ)) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  refine spectralSubspace_oddSquare_le_commonSpace_of_integer_tests
    (starIncidence Q b) (starIncidence_nonneg Q b)
    ((starIncidenceInt Q b).transpose * starIncidenceInt Q b) (starGram_map_int Q b)
    hΓ (starGram_row_sum_le Q b) (N := ρ ^ (70 * d)) hdisj label ?_ ?_ ?_ none
    (lo := lo) (hi := hi) hlo hhi hwidth hcounts
    (a := a) (fun i => (ha i).1) (fun i => (ha i).2) hO hA
  · intro i hi j hj h
    exact frozenLabel_eq_of_dist_le_two (hOF i hi) (hOF j hj)
      ((cellDist_le_one_of_starGram_ne_zero Q b h).trans (by decide))
  · intro c
    simpa only [← Nat.card_eq_fintype_card] using
      card_occupiedFrozenBlock_le_pow Q F R G hd hρ hD hG hdiam hR O hOF c
  · intro i _ x hx y hy hix hiy
    exact frozenLabels_agree_of_coupled_to_same_site cellDist_comm cellDist_triangle
      (hOF x hx) (hOF y hy) (cellDist_le_one_of_starGram_ne_zero Q b hix)
      (cellDist_le_one_of_starGram_ne_zero Q b hiy)

end QuantumPercolation.Finite
