import QuantumPercolation.Finite.LatticeIncidence
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Explicit positivity and rank of a single activation increment, Section 2.1. -/
namespace QuantumPercolation.Finite
open Matrix
noncomputable section
variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq o]

/-- The odd and even squares of nonnegative activations are positive
semidefinite; their nonzero spectra are therefore the positive spectra. -/
theorem oddSquare_posSemidef (B : Matrix e o ℝ) (a : o → ℝ) : (oddSquare B a).PosSemidef := by
  rw [oddSquare_eq_transpose_mul]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (B * diagonal (Real.sqrt ∘ a))

theorem evenSquare_posSemidef (B : Matrix e o ℝ) {a : o → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (evenSquare B a).PosSemidef := by
  rw [evenSquare_eq_mul_transpose B ha]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (B * diagonal (Real.sqrt ∘ a))

/-- Increasing one activation by a nonnegative amount adds a positive
semidefinite matrix of rank at most one. -/
theorem evenSquare_update_posSemidef_rank_le_one (B : Matrix e o ℝ)
    (a : o → ℝ) (i : o) {s : ℝ} (hs : 0 ≤ s) :
    let R := evenSquare B (Function.update a i (a i+s)) - evenSquare B a
    R.PosSemidef ∧ R.rank ≤ 1 := by
  dsimp only
  rw [evenSquare_update,add_sub_cancel_left]
  let w := fun y : e => B y i
  have hpos : (vecMulVec w w).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star w
  refine ⟨hpos.smul hs,?_⟩
  have hmul : s • vecMulVec w w = vecMulVec (s • w) w := by
    ext x y
    simp [vecMulVec_apply, mul_assoc]
  rw [hmul]
  exact Matrix.rank_vecMulVec_le _ _

/-- For a positive activation increment on a nonzero column the increment
has rank exactly one. -/
theorem evenSquare_update_posSemidef_rank_one (B : Matrix e o ℝ)
    (a : o → ℝ) (i : o) {s : ℝ} (hs : 0 < s) (hcol : ∃ y, B y i ≠ 0) :
    let R := evenSquare B (Function.update a i (a i+s)) - evenSquare B a
    R.PosSemidef ∧ R.rank = 1 := by
  let R := evenSquare B (Function.update a i (a i+s)) - evenSquare B a
  obtain ⟨hpos,hle⟩ := evenSquare_update_posSemidef_rank_le_one B a i hs.le
  refine ⟨hpos,le_antisymm hle ?_⟩
  obtain ⟨y,hy⟩ := hcol
  have hn : R y y ≠ 0 := by
    unfold R
    rw [evenSquare_update,add_sub_cancel_left,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
    exact mul_ne_zero hs.ne' (mul_ne_zero hy hy)
  apply Nat.succ_le_of_lt
  rw [Matrix.rank_eq_finrank_span_cols, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨R.col y, Submodule.subset_span ⟨y,rfl⟩⟩,?_⟩
  intro hz
  exact hn (congrArg (fun v : Submodule.span ℝ (Set.range R.col) => v.val y) hz)

omit [Fintype e] [Fintype o] [DecidableEq o] in
/-- Retaining every even neighbor ensures a nonempty star has a nonzero
incidence column in any finite odd box. -/
theorem exists_starIncidence_ne_zero {d : ℕ} (Q : Finset (OddSite d))
    (b : StarPatterns d) (i : Q) (h : ∃ k, b i.val k = true) :
    ∃ y : evenNeighbors Q, starIncidence Q b y i ≠ 0 := by
  obtain ⟨k,hk⟩ := h
  let y : evenNeighbors Q := ⟨starNeighbor i.val k,starNeighbor_mem_evenNeighbors i.property k⟩
  refine ⟨y,?_⟩
  rw [starIncidence_apply_incidenceDirection, (incidenceDirection_eq_some_iff Q y i k).mpr rfl]
  simp [hk]

omit [Fintype e] [Fintype o] [DecidableEq o] in
/-- The actual nonempty-star model has a positive rank-one increment for
a strictly increased activation. -/
theorem star_evenSquare_update_posSemidef_rank_one {d : ℕ} (Q : Finset (OddSite d))
    (b : StarPatterns d) (a : Q → ℝ) (i : Q) {s : ℝ} (hs : 0 < s)
    (h : ∃ k, b i.val k = true) :
    let R := evenSquare (starIncidence Q b) (Function.update a i (a i+s)) -
      evenSquare (starIncidence Q b) a
    R.PosSemidef ∧ R.rank = 1 :=
  evenSquare_update_posSemidef_rank_one (starIncidence Q b) a i hs
    (exists_starIncidence_ne_zero Q b i h)

end
end QuantumPercolation.Finite
