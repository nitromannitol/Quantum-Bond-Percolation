import QuantumPercolation.CutOrthogonal
import QuantumPercolation.TestedCut

/-! Restricting a parent equation to the child without losing a neighboring row. -/

namespace QuantumPercolation
open Matrix Finite
open scoped InnerProductSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {K : Matrix ι ι ℝ} {O A S : Set ι} {a u : ι → ℝ} {t : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem child_mulVec (emb : κ ↪ ι) {i : κ}
    (h : ∀ j, K (emb i) j ≠ 0 → j ∈ Set.range emb) (v : ι → ℝ) :
    (K.submatrix emb emb *ᵥ (v ∘ emb)) i = (K *ᵥ v) (emb i) := by
  refine (mulVec_extend_zero K emb (v ∘ emb) (emb i)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : K (emb i) j = 0
  · simp [hz]
  obtain ⟨l,rfl⟩ := h j hz
  rw [emb.injective.extend_apply]
  rfl

theorem child_weightedGram (emb : κ ↪ ι) {i : κ}
    (h : ∀ j, K (emb i) j ≠ 0 → j ∈ Set.range emb) :
    ((t • (1 : Matrix κ κ ℝ) - weightedGram (K.submatrix emb emb) (a ∘ emb)) *ᵥ
      (u ∘ emb)) i = ((t • (1 : Matrix ι ι ℝ) - weightedGram K a) *ᵥ u) (emb i) := by
  simp only [weightedGram,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,
    ← mulVec_mulVec,mulVec_diagonal]
  have he : diagonal (Real.sqrt ∘ (a ∘ emb)) *ᵥ (u ∘ emb) =
      (diagonal (Real.sqrt ∘ a) *ᵥ u) ∘ emb := by
    funext j
    simp only [Function.comp_apply,mulVec_diagonal]
  rw [he,child_mulVec emb h]
  rfl

end QuantumPercolation
