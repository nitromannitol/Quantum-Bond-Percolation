import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

/-! Rank cap for successful layers in §5.2. The fields are all evaluated
using the same fully sampled linear map. -/

namespace QuantumPercolation
open Matrix
open scoped Matrix
variable {ι E G : Type} [Fintype G]

theorem success_rank_cap (T : Matrix E G ℝ) (s : Finset ι) (site : s → E)
    (v : s → G → ℝ) {k : ℕ} (hk : Fintype.card G ≤ k)
    {a b : ℝ} (hgap : k * b < a)
    (hdiag : ∀ i, a ≤ |(T *ᵥ v i) (site i)|)
    (hoff : ∀ i j, i ≠ j → |(T *ᵥ v i) (site j)| ≤ b) :
    s.card ≤ k := by
  classical
  by_contra! h
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq (show k+1 ≤ s.card from h)
  let e : t ↪ s := ⟨fun i => ⟨i.val,ht i.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun x : s => x.val) he)⟩
  let A : Matrix t G ℝ := fun i => T (site (e i))
  let B : Matrix G t ℝ := fun j i => v (e i) j
  have he (i j : t) : (A * B) j i = (T *ᵥ v (e i)) (site (e j)) := rfl
  have hd : (A * B).det ≠ 0 := by
    apply det_ne_zero_of_sum_col_lt_diag
    intro i
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase i, b := by
        apply Finset.sum_le_sum
        intro j hj
        rw [he,Real.norm_eq_abs]
        exact hoff _ _ (e.injective.ne (Finset.mem_erase.mp hj).1.symm)
      _ = k * b := by simp [Finset.card_erase_of_mem,htc]
      _ < _ := by rw [he, Real.norm_eq_abs]; exact hgap.trans_le (hdiag _)
  have hr := (rank_mul_le_left A B).trans (A.rank_le_card_width.trans hk)
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)),
    Fintype.card_coe, htc] at hr
  exact Nat.not_succ_le_self k hr

theorem success_layer_cap [LinearOrder ι] (T : Matrix E G ℝ) (s : Finset ι)
    (site : s → E) (v : s → G → ℝ) {k : ℕ} (hk : Fintype.card G ≤ k)
    {A δ : ℝ} (hδ : δ ≤ 1) (hδ₀ : 0 ≤ δ)
    (hgap : k * (Real.sqrt δ + 2 * δ * A) < 1 / (4*A))
    (hdiag : ∀ i, 1 / (4*A) ≤ |(T *ᵥ v i) (site i)|)
    (hearly : ∀ i j, j < i → |(T *ᵥ v i) (site j)| ≤ Real.sqrt δ + 2 * δ * A)
    (hlate : ∀ i j, i < j → |(T *ᵥ v i) (site j)| ≤ δ * (1 + 2*A)) :
    s.card ≤ k := by
  apply success_rank_cap T s site v hk hgap hdiag
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · apply (hlate i j h).trans
    have hle : δ ≤ Real.sqrt δ := (Real.le_sqrt hδ₀ hδ₀).mpr (by nlinarith)
    linarith
  · exact hearly i j h

end QuantumPercolation
