import QuantumPercolation.Finite.CommonBlocks
import QuantumPercolation.Finite.Counts
import QuantumPercolation.Finite.LatticeIncidence

/-! Restricting the odd columns leaves the principal Gram block unchanged
when all even neighbors of the smaller set are kept. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

variable {d : ℕ} {Q Q' : Finset (OddSite d)}

/-- Inclusion of the odd columns of a smaller box. -/
def oddSetInclusion (h : Q ⊆ Q') : Q ↪ Q' where
  toFun x := ⟨x.val, h x.property⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun z : Q' => z.val) he)

/-- An even row of the smaller box is also a row of the larger box. -/
theorem evenNeighbors_mono (h : Q ⊆ Q') : evenNeighbors Q ⊆ evenNeighbors Q' := by
  intro y hy
  obtain ⟨x, hx, he⟩ := Finset.mem_biUnion.mp hy
  exact Finset.mem_biUnion.mpr ⟨x, h hx, he⟩

/-- Inclusion of the even rows of a smaller box. -/
def evenSetInclusion (h : Q ⊆ Q') : evenNeighbors Q ↪ evenNeighbors Q' where
  toFun y := ⟨y.val, evenNeighbors_mono h y.property⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun z : evenNeighbors Q' => z.val) he)

theorem starGram_eq_submatrix (h : Q ⊆ Q') (b : StarPatterns d) :
    gram (starIncidence Q b) =
      (gram (starIncidence Q' b)).submatrix (oddSetInclusion h) (oddSetInclusion h) := by
  classical
  ext x z
  rw [Matrix.submatrix_apply, gram_apply, gram_apply]
  let f := fun y : evenNeighbors Q' =>
    starIncidence Q' b y (oddSetInclusion h x) * starIncidence Q' b y (oddSetInclusion h z)
  calc
    _ = ∑ y ∈ Finset.univ.map (evenSetInclusion h), f y :=
      (Finset.sum_map _ _ _).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      have hzero : starIncidence Q' b y (oddSetInclusion h x) = 0 := by
        rw [starIncidence_apply]
        apply Finset.sum_eq_zero
        intro k _
        exact if_neg fun hk => by
          have hx : y.val ∈ evenNeighbors Q := hk.1 ▸ starNeighbor_mem_evenNeighbors x.property k
          exact hy (Finset.mem_map.mpr ⟨⟨y.val, hx⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      simp [f, hzero]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
theorem sum_extend_zero_mul (emb : m ↪ n) (v : m → ℝ) (f : n → ℝ) :
    ∑ i, Function.extend emb v 0 i * f i = ∑ j, v j * f (emb j) := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.map emb, Function.extend emb v 0 i * f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ ∃ j, emb j = i := by
        rintro ⟨j, hj⟩
        exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
      simp [Function.extend_apply' _ _ _ hn]
    _ = _ := by simp [Finset.sum_map, emb.injective.extend_apply]

/-- Zero extending the vector computes the quadratic form of the
principal submatrix. -/
theorem matrixQuadratic_extend_zero (K : Matrix n n ℝ) (emb : m ↪ n) (v : m → ℝ) :
    K.toQuadraticForm' (Function.extend emb v 0) = (K.submatrix emb emb).toQuadraticForm' v := by
  simp only [matrixQuadratic_apply, dotProduct, sum_extend_zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_extend_zero]
  rfl

omit [DecidableEq m] [DecidableEq n] in
theorem sum_sq_extend_zero (emb : m ↪ n) (v : m → ℝ) :
    ∑ i, (Function.extend emb v 0 i) ^ 2 = ∑ j, (v j) ^ 2 := by
  simp only [pow_two, sum_extend_zero_mul, emb.injective.extend_apply]

end QuantumPercolation.Finite
