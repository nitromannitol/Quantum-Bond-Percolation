import QuantumPercolation.Finite.Persistence
import QuantumPercolation.Finite.Bounds

/-! The positive-energy spectra of the binary tests come from the
integer principal blocks on the occupied sites. -/

namespace QuantumPercolation.Finite

open Matrix Module.End
open scoped Matrix Classical

variable {e o c : Type*} [Fintype e] [Fintype o] [DecidableEq o]

/-- Principal indices of one occupied block. -/
abbrev OccupiedBlock (O : Set o) (label : o → c) (b : c) :=
  {i : o // i ∈ O ∧ label i = b}

/-- The principal matrix supported on one occupied block. -/
def occupiedBlockMatrix {R : Type*} (K : Matrix o o R) (O : Set o) (label : o → c) (b : c) :
    Matrix (OccupiedBlock O label b) (OccupiedBlock O label b) R :=
  K.submatrix Subtype.val Subtype.val

theorem oddSquare_binary_apply (B : Matrix e o ℝ) (O : Set o) (i j : o) :
    oddSquare B (binaryActivation O) i j =
      if i ∈ O ∧ j ∈ O then gram B i j else 0 := by
  by_cases hi : i ∈ O <;> by_cases hj : j ∈ O <;>
    simp [oddSquare, binaryActivation, hi, hj]

/-- At a nonzero energy a binary odd eigenvalue lies in at least one
occupied principal block, provided there are no cross-label entries. -/
theorem exists_occupiedBlock_hasEigenvalue (B : Matrix e o ℝ) (O : Set o) (label : o → c)
    (hblock : ∀ i ∈ O, ∀ j ∈ O, gram B i j ≠ 0 → label i = label j) {t : ℝ}
    (ht : t ≠ 0) (heig : HasEigenvalue (oddSquare B (binaryActivation O)).toEuclideanLin t) :
    ∃ b, HasEigenvalue (occupiedBlockMatrix (gram B) O label b).toEuclideanLin t := by
  obtain ⟨v, hv, hnv⟩ := heig.exists_hasEigenvector
  have heq : oddSquare B (binaryActivation O) *ᵥ (⇑v) = t • (⇑v) :=
    congrArg WithLp.ofLp (mem_eigenspace_iff.mp hv)
  have hs (i : o) (hi : i ∉ O) : v i = 0 := by
    have h := congrFun heq i
    change (∑ j, oddSquare B (binaryActivation O) i j * v j) = t * v i at h
    simp only [oddSquare_binary_apply, hi, false_and, if_false, zero_mul, Finset.sum_const_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left ht
  have hsome : ∃ i : o, v i ≠ 0 := by
    by_contra! hz
    exact hnv (PiLp.ext (fun i => by simp [hz i]))
  obtain ⟨i, hi⟩ := hsome
  have hiO : i ∈ O := by_contra fun h => hi (hs i h)
  let b := label i
  let J := OccupiedBlock O label b
  let w : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j => v j.val)
  refine ⟨b, hasEigenvalue_of_hasEigenvector (x := w) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩⟩
  · apply PiLp.ext
    intro j
    let emb : J ↪ o := Function.Embedding.subtype _
    change (∑ k : J, gram B j.val k.val * v k.val) = t * v j.val
    calc
      _ = ∑ k ∈ Finset.univ.map emb, oddSquare B (binaryActivation O) j.val k * v k := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro k _
        change gram B j.val k.val * v k.val =
          oddSquare B (binaryActivation O) j.val k.val * v k.val
        simp [oddSquare_binary_apply, j.property.1, k.property.1]
      _ = ∑ k, oddSquare B (binaryActivation O) j.val k * v k := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        by_cases hO : k ∈ O
        · have hn : gram B j.val k = 0 := by
            by_contra h
            have hb := hblock j.val j.property.1 k hO h
            exact hk (Finset.mem_map.mpr ⟨⟨k, hO, hb.symm.trans j.property.2⟩, Finset.mem_univ _, rfl⟩)
          simp [oddSquare_binary_apply, hn, j.property.1, hO]
        · simp [oddSquare_binary_apply, hO]
      _ = _ := congrFun heq j.val
  · intro h
    apply hi
    have hi' : i ∈ O ∧ label i = b := ⟨hiO, rfl⟩
    exact congrArg (fun u : EuclideanSpace ℝ J => u ⟨i, hi'⟩) h

omit [DecidableEq o] in
private theorem abs_row_sum_occupiedBlock_le (B : Matrix e o ℝ) (hB : ∀ y i, 0 ≤ B y i)
    {Γ : ℝ} (hrow : ∀ i, ∑ j, gram B i j ≤ Γ) (O : Set o) (label : o → c) (b : c)
    (i : OccupiedBlock O label b) :
    ∑ j, |occupiedBlockMatrix (gram B) O label b i j| ≤ Γ := by
  let emb : OccupiedBlock O label b ↪ o := Function.Embedding.subtype _
  have hsum :
      (∑ j, |occupiedBlockMatrix (gram B) O label b i j|) =
        ∑ j ∈ Finset.univ.map emb, |gram B i.val j| := by
    change (∑ j : OccupiedBlock O label b, |gram B i.val (emb j)|) =
      ∑ j ∈ Finset.univ.map emb, |gram B i.val j|
    exact (Finset.sum_map Finset.univ emb (fun j : o => |gram B i.val j|)).symm
  rw [hsum]
  simp_rw [abs_of_nonneg (gram_nonneg B hB i.val _)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => gram_nonneg B hB i.val j)).trans (hrow i.val)

/-- Two binary tests of bounded block sizes have uniform separation
between any two unequal nonzero eigenvalues, including when the
occupied sets and their block partitions differ. -/
theorem inv_pow_sq_le_abs_binary_eigenvalue_sub
    {c' : Type*} (B : Matrix e o ℝ) (hB : ∀ y i, 0 ≤ B y i) (K : Matrix o o ℤ)
    (hK : K.map (Int.castRingHom ℝ) = gram B)
    {Γ : ℝ} (hΓ : 1 ≤ 2 * Γ) (hrow : ∀ i, ∑ j, gram B i j ≤ Γ) {N : ℕ}
    (O O' : Set o) (label : o → c) (label' : o → c')
    (hblock : ∀ i ∈ O, ∀ j ∈ O, gram B i j ≠ 0 → label i = label j)
    (hblock' : ∀ i ∈ O', ∀ j ∈ O', gram B i j ≠ 0 → label' i = label' j)
    (hsize : ∀ b, Fintype.card (OccupiedBlock O label b) ≤ N)
    (hsize' : ∀ b, Fintype.card (OccupiedBlock O' label' b) ≤ N)
    {t t' : ℝ} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (he : HasEigenvalue (oddSquare B (binaryActivation O)).toEuclideanLin t)
    (he' : HasEigenvalue (oddSquare B (binaryActivation O')).toEuclideanLin t')
    (hne : t ≠ t') : ((2 * Γ) ^ (N ^ 2))⁻¹ ≤ |t - t'| := by
  obtain ⟨b, hb⟩ := exists_occupiedBlock_hasEigenvalue B O label hblock ht he
  obtain ⟨b', hb'⟩ := exists_occupiedBlock_hasEigenvalue B O' label' hblock' ht' he'
  let K₁ := occupiedBlockMatrix K O label b
  let K₂ := occupiedBlockMatrix K O' label' b'
  have hK₁ : K₁.map (Int.castRingHom ℝ) = occupiedBlockMatrix (gram B) O label b := by
    rw [← hK]
    rfl
  have hK₂ : K₂.map (Int.castRingHom ℝ) = occupiedBlockMatrix (gram B) O' label' b' := by
    rw [← hK]
    rfl
  have hHerm : (gram B).IsHermitian := by
    rw [gram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_conjTranspose_mul_self B
  have hh₁ : (K₁.map (Int.castRingHom ℝ)).IsHermitian := by
    rw [hK₁]
    exact hHerm.submatrix _
  have hh₂ : (K₂.map (Int.castRingHom ℝ)).IsHermitian := by
    rw [hK₂]
    exact hHerm.submatrix _
  have hs₁ : t ∈ spectrum ℝ (K₁.map (Int.castRingHom ℝ)) := by
    rw [hK₁, ← Matrix.spectrum_toLpLin 2]
    exact hb.mem_spectrum
  have hs₂ : t' ∈ spectrum ℝ (K₂.map (Int.castRingHom ℝ)) := by
    rw [hK₂, ← Matrix.spectrum_toLpLin 2]
    exact hb'.mem_spectrum
  obtain ⟨i, hi⟩ := hh₁.spectrum_real_eq_range_eigenvalues ▸ hs₁
  obtain ⟨j, hj⟩ := hh₂.spectrum_real_eq_range_eigenvalues ▸ hs₂
  have hrow₁ (i : OccupiedBlock O label b) : ∑ j, |(K₁ i j : ℝ)| ≤ Γ := by
    change ∑ j, |(K₁.map (Int.castRingHom ℝ)) i j| ≤ Γ
    rw [hK₁]
    exact abs_row_sum_occupiedBlock_le B hB hrow O label b i
  have hrow₂ (i : OccupiedBlock O' label' b') : ∑ j, |(K₂ i j : ℝ)| ≤ Γ := by
    change ∑ j, |(K₂.map (Int.castRingHom ℝ)) i j| ≤ Γ
    rw [hK₂]
    exact abs_row_sum_occupiedBlock_le B hB hrow O' label' b' i
  rw [← hi, ← hj]
  exact inv_two_mul_pow_sq_le_abs_eigenvalue_sub K₁ K₂ hh₁ hh₂ hΓ (hsize b) (hsize' b')
    hrow₁ hrow₂ i j (fun h => hne (hi.symm.trans (h.trans hj)))

end QuantumPercolation.Finite
