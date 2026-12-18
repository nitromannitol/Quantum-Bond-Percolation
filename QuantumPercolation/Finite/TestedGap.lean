import QuantumPercolation.Finite.GapScales
import QuantumPercolation.Finite.SingleSiteBlock
import QuantumPercolation.Finite.UniformGap

/-! The finite deterministic core of the two-level gap argument, starting
from equality at the two binary extremes. -/

namespace QuantumPercolation.Finite

open Matrix Module.End
open scoped Classical

variable {e o c : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

omit [Fintype o] in
/-- Turning on one site in a binary test is insertion into the occupied set. -/
theorem binaryActivation_insert_eq (O : Set o) (i : o) :
    binaryActivation (insert i O) = Function.update (binaryActivation O) i 1 := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [binaryActivation]
  · simp [binaryActivation, Set.mem_insert_iff, hj]

/-- Equality of the two extreme counts gives equality for all
compatible continuous activations. -/
theorem strictCountAbove_evenSquare_eq_of_binary_extremes (B : Matrix e o ℝ)
    {O A : Set o} {a : o → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0)
    (t : ℝ) (hextreme :
      strictCountAbove (evenSquare B (binaryActivation (O ∪ A))) t =
        strictCountAbove (evenSquare B (binaryActivation O)) t) :
    strictCountAbove (evenSquare B a) t = strictCountAbove (evenSquare B (binaryActivation O)) t := by
  have hmin : binaryActivation O ≤ a := by
    intro i
    by_cases hi : i ∈ O
    · simp [binaryActivation, hi, hO i hi]
    · simpa [binaryActivation, hi] using ha i
  have hmax : a ≤ binaryActivation (O ∪ A) := by
    intro i
    by_cases hi : i ∈ O ∪ A
    · simpa [binaryActivation, hi] using ha' i
    · rw [hA i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))]
      simp [binaryActivation, hi]
  have h₁ := strictCountAbove_evenSquare_mono B hmin t
  have h₂ := strictCountAbove_evenSquare_mono B hmax t
  rw [hextreme] at h₂
  exact le_antisymm h₂ h₁

/-- The binary tests consist of the occupied frozen set and each of its
single-site additions. Integer separation applies to all their nonzero
eigenvalues. If both extreme counts match at each endpoint, the window
is confined to the common subspace for every completion. -/
theorem spectralSubspace_oddSquare_le_commonSpace_of_integer_tests
    (B : Matrix e o ℝ) (hB : ∀ y i, 0 ≤ B y i) (K : Matrix o o ℤ)
    (hK : K.map (Int.castRingHom ℝ) = gram B)
    {Γ : ℝ} (hΓ : 1 ≤ 2 * Γ) (hrow : ∀ i, ∑ j, gram B i j ≤ Γ) {N : ℕ}
    {O A : Set o} (hdisj : Disjoint O A) (label : o → c)
    (hblock : ∀ i ∈ O, ∀ j ∈ O, gram B i j ≠ 0 → label i = label j)
    (hsize : ∀ b, Fintype.card (OccupiedBlock O label b) ≤ N)
    (hjoin : ∀ i ∈ A, ∀ x ∈ O, ∀ y ∈ O, gram B i x ≠ 0 → gram B i y ≠ 0 → label x = label y)
    (labelDefault : c)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    (hwidth : hi - lo ≤ ((2 * Γ) ^ ((N + 1) ^ 2))⁻¹)
    (hcounts : ∀ t ∈ ({lo, hi} : Set ℝ),
      strictCountAbove (evenSquare B (binaryActivation (O ∪ A))) t =
        strictCountAbove (evenSquare B (binaryActivation O)) t)
    {a : o → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hO : ∀ i ∈ O, a i = 1) (hA : ∀ i ∉ O, i ∉ A → a i = 0) :
    spectralSubspace (oddSquare B a).toEuclideanLin (Set.Ioc lo hi) ≤ commonSpace (gram B) O A := by
  have hs b : Fintype.card (OccupiedBlock O label b) ≤ N + 1 :=
    (hsize b).trans (Nat.le_succ _)
  apply spectralSubspace_oddSquare_le_commonSpace_of_two_counts B O A hdisj hlo hhi _ _ ha ha' hO hA
  · intro t ht he
    have ht0 := ne_of_gt (hlo.trans_lt ht.1)
    constructor
    · intro u hu he'
      apply eq_of_mem_Ioc_of_separation hu ht hwidth
      exact inv_pow_sq_le_abs_binary_eigenvalue_sub B hB K hK hΓ hrow O O label label
        hblock hblock hs hs (ne_of_gt (hlo.trans_lt hu.1)) ht0 he' he
    · intro i hi u hu he'
      rw [← binaryActivation_insert_eq] at he'
      have hsizeNat : ∀ b, Nat.card (OccupiedBlock O label b) ≤ N := by
        simpa only [← Nat.card_eq_fintype_card] using hsize
      obtain ⟨label', hblock', hsize'⟩ :=
        exists_singleSite_blockPartition (gram B) (gram_transpose B) O label labelDefault
          (fun h => Set.disjoint_left.mp hdisj h hi) hblock (hjoin i hi) hsizeNat
      apply eq_of_mem_Ioc_of_separation hu ht hwidth
      exact inv_pow_sq_le_abs_binary_eigenvalue_sub B hB K hK hΓ hrow (insert i O) O
        label' label hblock' hblock (by simpa only [← Nat.card_eq_fintype_card] using hsize') hs (ne_of_gt (hlo.trans_lt hu.1)) ht0 he' he
  · intro a' ha0 ha1 haO haA
    exact ⟨strictCountAbove_evenSquare_eq_of_binary_extremes B ha0 ha1 haO haA lo
        (hcounts lo (Set.mem_insert _ _)),
      strictCountAbove_evenSquare_eq_of_binary_extremes B ha0 ha1 haO haA hi
        (hcounts hi (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

end QuantumPercolation.Finite
