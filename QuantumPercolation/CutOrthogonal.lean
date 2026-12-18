import QuantumPercolation.CutSummand

/-! Orthogonality of either local right-hand vector to the discarded modes. -/

namespace QuantumPercolation
open Matrix Finite
open scoped InnerProductSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {K : Matrix ι ι ℝ} {O A S : Set ι} {t : ℝ}

theorem cut_orthogonal (emb : κ ↪ ι)
    (hb : ∀ i ∈ O, ∀ j ∈ O, K i j ≠ 0 → (i ∈ S ↔ j ∈ S))
    (hf : ∀ i ∈ A, ∀ j ∈ O, ∀ k ∈ O, K i j ≠ 0 → K i k ≠ 0 → (j ∈ S ↔ k ∈ S))
    (hfar : ∀ i ∉ Set.range emb, ∀ j ∈ O ∩ S, K i j = 0)
    {u : ι → ℝ} (hu : WithLp.toLp 2 u ∈ (commonSpace K O A)ᗮ)
    {y : κ → ℝ} (hy : ∀ i, emb i ∈ O → y i = S.indicator u (emb i)) :
    WithLp.toLp 2 y ∈ (commonSpace (K.submatrix emb emb) (emb ⁻¹' O) (emb ⁻¹' A))ᗮ := by
  classical
  let Y : EuclideanSpace ℝ κ := WithLp.toLp 2 y
  suffices h : commonSpace (K.submatrix emb emb) (emb ⁻¹' O) (emb ⁻¹' A) ≤
      LinearMap.ker (innerₛₗ ℝ Y) from
    (Submodule.mem_orthogonal' _ _).mpr fun _ hv => LinearMap.mem_ker.mp (h hv)
  apply iSup_le
  intro t v hv
  let w := (emb ⁻¹' S).indicator (⇑v)
  have hw := cut_summand (S := emb ⁻¹' S)
    (fun i hi j hj hn => hb _ hi _ hj hn)
    (fun i hi j hj k hk hn hn' => hf _ hi _ hj _ hk hn hn') hv
  have he : WithLp.toLp 2 (Function.extend emb w 0) ∈ commonSummand K (O ∩ S) (A ∪ (O \ S)) t :=
    extend_zero_mem_commonSummand K emb (v := WithLp.toLp 2 w) (O' := O ∩ S) (A' := A ∪ (O \ S)) (t := t) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun i hi j hj => hfar i hi _ hj) hw
  have hm : WithLp.toLp 2 (Function.extend emb w 0) ∈ commonSpace K O A :=
    le_iSup (commonSummand K O A) t
      (commonSummand_le_commonSummand_of_freeze (fun _ h => h.1) (fun _ h => Or.inl h)
        (fun _ h => Or.inr ⟨h.1,fun hs => h.2 ⟨h.1,hs⟩⟩) t he)
  have ho := (Submodule.mem_orthogonal' _ _).mp hu _ hm
  apply LinearMap.mem_ker.mpr
  rw [innerₛₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at ho
  change Function.extend emb w 0 ⬝ᵥ u = 0 at ho
  rw [dotProduct_comm] at ho
  change (v.ofLp ⬝ᵥ y) = 0
  rw [← ho]
  have heq := mulVec_extend_zero (fun _ _j => u _j : Matrix ι ι ℝ) emb w
  by_cases hn : Nonempty ι
  · obtain ⟨x⟩ := hn
    refine Eq.trans ?_ (heq x).symm
    apply Finset.sum_congr rfl
    intro i _
    change v i * y i = u (emb i) * w i
    by_cases hi : emb i ∈ O
    · rw [hy i hi]
      by_cases hs : emb i ∈ S <;> simp [w,hs,mul_comm]
    · simp [w,Set.indicator,hv.1 i hi]
  · letI : IsEmpty ι := not_nonempty_iff.mp hn
    letI : IsEmpty κ := ⟨fun i => isEmptyElim (emb i)⟩
    simp [dotProduct]

end QuantumPercolation
