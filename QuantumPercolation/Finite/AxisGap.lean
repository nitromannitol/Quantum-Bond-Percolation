import QuantumPercolation.Finite.InitialScale

/-! A finite Dirichlet estimate from parallel axis paths. The lower
endpoints represent one exterior layer of the zero extension. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix

private theorem path_poincare_fin {s : ℕ} (f : Fin (s + 1) → ℝ) (h0 : f 0 = 0) :
    ∑ j, f j ^ 2 ≤ (s : ℝ)^2 * ∑ j : Fin s, (f j.succ - f j.castSucc) ^ 2 := by
  let F := fun n : ℕ => if h : n < s + 1 then f ⟨n, h⟩ else 0
  have h := path_poincare F s (by simpa [F] using h0)
  rw [Fin.sum_univ_succ, h0, zero_pow (by decide), zero_add]
  have hL : ∑ j ∈ Finset.range s, F (j + 1) ^ 2 = ∑ j : Fin s, f j.succ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [F, dif_pos (Nat.succ_lt_succ j.isLt)]
    rfl
  have hR : ∑ j ∈ Finset.range s, (F (j + 1) - F j) ^ 2 =
      ∑ j : Fin s, (f j.succ - f j.castSucc) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [F]
    rw [dif_pos (Nat.succ_lt_succ j.isLt), dif_pos (Nat.lt_succ_of_lt j.isLt)]
    rfl
  rwa [hL, hR] at h

variable {o c : Type*} [Fintype o] [DecidableEq o] [Fintype c]

/-- A family of disjoint paths, with one exterior zero endpoint per
path, supplies a lower bound for the difference form. -/
theorem dirichlet_le_of_parallel_paths {s : ℕ} (K : Matrix o o ℝ) (hK : K.IsSymm)
    (hK0 : ∀ i j, 0 ≤ K i j) (Γ : ℝ) (hrow : ∀ i, ∑ j, K i j ≤ Γ)
    (p : c × Fin (s + 1) ↪ o) (x : o → ℝ)
    (h0 : ∀ k, x (p (k, 0)) = 0)
    (hzero : ∀ i ∉ Set.range p, x i = 0)
    (hstep : ∀ (k : c) (j : Fin s), 1 ≤ K (p (k, j.castSucc)) (p (k, j.succ))) :
    ∑ i, (x i) ^ 2 ≤ (s : ℝ)^2 * ((Γ • (1 : Matrix o o ℝ) - K).toQuadraticForm' x) := by
  classical
  let L (k : c) (j : Fin s) := p (k, j.castSucc)
  let U (k : c) (j : Fin s) := p (k, j.succ)
  let f (i j : o) := K i j * (x i - x j) ^ 2
  let g (k : c) (j : Fin s) := (x (U k j) - x (L k j)) ^ 2
  let edge : Bool × (c × Fin s) → o × o := fun z =>
    if z.1 then (L z.2.1 z.2.2, U z.2.1 z.2.2) else (U z.2.1 z.2.2, L z.2.1 z.2.2)
  have hinj : Function.Injective edge := by
    rintro ⟨b, k, i⟩ ⟨b', k', j⟩ h
    have h₁ : (edge (b, k, i)).1 = (edge (b', k', j)).1 := congrArg Prod.fst h
    have h₂ : (edge (b, k, i)).2 = (edge (b', k', j)).2 := congrArg Prod.snd h
    cases b <;> cases b' <;> simp [edge, L, U, p.injective.eq_iff] at h₁ h₂ ⊢
    · exact ⟨h₁.1, Fin.ext (congrArg Fin.val h₁.2)⟩
    · have e₁ := congrArg Fin.val h₁.2
      have e₂ := congrArg Fin.val h₂.2
      simp at e₁ e₂
      omega
    · have e₁ := congrArg Fin.val h₁.2
      have e₂ := congrArg Fin.val h₂.2
      simp at e₁ e₂
      omega
    · exact ⟨h₁.1, Fin.ext (congrArg Fin.val h₁.2)⟩
  have hpaths : 2 * (∑ k, ∑ j, g k j) ≤ ∑ z, f (edge z).1 (edge z).2 := by
    rw [Fintype.sum_prod_type, show (Finset.univ : Finset Bool) = {true, false} by decide]
    simp only [Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, Fintype.sum_prod_type]
    rw [two_mul]
    apply add_le_add <;> apply Finset.sum_le_sum <;> intro k _ <;>
      apply Finset.sum_le_sum <;> intro j _
    · change (x (U k j) - x (L k j)) ^ 2 ≤ K (L k j) (U k j) * (x (L k j) - x (U k j)) ^ 2
      rw [show (x (L k j) - x (U k j)) ^ 2 = (x (U k j) - x (L k j)) ^ 2 by ring]
      exact le_mul_of_one_le_left (sq_nonneg _) (hstep k j)
    · change g k j ≤ K (U k j) (L k j) * g k j
      rw [show K (U k j) (L k j) = K (L k j) (U k j) from congrFun (congrFun hK _ ) _]
      exact le_mul_of_one_le_left (sq_nonneg _) (hstep k j)
  have hfull : ∑ z, f (edge z).1 (edge z).2 ≤ ∑ i, ∑ j, f i j := by
    rw [← Fintype.sum_prod_type (fun z : o × o => f z.1 z.2)]
    let emb : Bool × (c × Fin s) ↪ o × o := ⟨edge, hinj⟩
    calc
      _ = ∑ z ∈ Finset.univ.map emb, f z.1 z.2 :=
        (Finset.sum_map _ emb (fun z : o × o => f z.1 z.2)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg (hK0 _ _) (sq_nonneg _))
  have htrace : ∑ i, (x i) ^ 2 = ∑ k, ∑ j, (x (p (k, j))) ^ 2 := by
    rw [← Fintype.sum_prod_type (fun z : c × Fin (s + 1) => (x (p z))^2)]
    symm
    calc
      _ = ∑ i ∈ Finset.univ.map p, (x i) ^ 2 := (Finset.sum_map _ p _).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hn : i ∉ Set.range p := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
        simp [hzero i hn]
  have hForm : ∑ k, ∑ j, g k j ≤ (Γ • (1 : Matrix o o ℝ) - K).toQuadraticForm' x := by
    have hf := hpaths.trans hfull
    rw [diagonal_deficit_form K hK]
    have hn : 0 ≤ ∑ i, (Γ - ∑ j, K i j) * x i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hrow i)) (sq_nonneg _)
    change 2 * (∑ k, ∑ j, g k j) ≤ ∑ i, ∑ j, K i j * (x i - x j) ^ 2 at hf
    linarith
  rw [htrace]
  calc
    _ ≤ ∑ k, (s : ℝ)^2 * ∑ j, g k j :=
      Finset.sum_le_sum fun k _ => path_poincare_fin (fun j => x (p (k, j))) (h0 k)
    _ = (s : ℝ)^2 * ∑ k, ∑ j, g k j := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hForm (sq_nonneg _)

end QuantumPercolation.Finite
