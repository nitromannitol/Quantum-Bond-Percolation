import QuantumPercolation.CutMatrix

/-! The two local resolvent identities, with a common cut and activation. -/

namespace QuantumPercolation
open Matrix Finite
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K R : Matrix ι ι ℝ}
  {S F O A : Set ι} {t : ℝ} {x : ι} {a v f : ι → ℝ}

def weightedGram (K : Matrix ι ι ℝ) (a : ι → ℝ) :=
  diagonal (Real.sqrt ∘ a) * K * diagonal (Real.sqrt ∘ a)

theorem cut_symmetric (hx : x ∈ S) (hfree : ∀ i ∉ S, ∀ j ∈ S, K i j ≠ 0 → i ∉ F)
    (hR : IsProjectedInverse (commonSpace K O A)
      (t • (1 : Matrix ι ι ℝ) - weightedGram K (cutActivation S F a)) R)
    (hv : WithLp.toLp 2 (S.indicator v) ∈ (commonSpace K O A)ᗮ)
    (he : ∀ i ∈ S, ((t • (1 : Matrix ι ι ℝ) - weightedGram K a) *ᵥ v) i = 0) :
    v x = (R *ᵥ ((Real.sqrt ∘ cutActivation S F a) *
      cutSource K S 0 ((Real.sqrt ∘ a) * v))) x := by
  have hm := cut_matrix (a := a) (y := v) (w := (Real.sqrt ∘ a)*v) (f := 0) (t := t)
    hfree (fun _ _ => rfl) (by
      intro i hi
      specialize he i hi
      rw [weightedGram,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,sub_eq_zero,← mulVec_mulVec,← mulVec_mulVec,mulVec_diagonal] at he
      rw [show diagonal (Real.sqrt ∘ a) *ᵥ v = (Real.sqrt ∘ a)*v from
        funext (mulVec_diagonal _ _)] at he
      simpa using he)
  exact (Set.indicator_of_mem hx v).symm.trans (congrFun (projected_exact hR hm hv) x)

theorem cut_field (hx : x ∈ S) (hfree : ∀ i ∉ S, ∀ j ∈ S, K i j ≠ 0 → i ∉ F)
    (hR : IsProjectedInverse (commonSpace K O A)
      (t • (1 : Matrix ι ι ℝ) - weightedGram K (cutActivation S F a)) R)
    (hv : x ∈ A ∨ WithLp.toLp 2 (S.indicator ((Real.sqrt ∘ a)*v)) ∈ (commonSpace K O A)ᗮ)
    (ha : ∀ i, 0 ≤ a i) (ho : ∀ i ∈ O, cutActivation S F a i = 1)
    (he : ∀ i ∈ S, t * v i = f i + (K *ᵥ (a*v)) i) :
    t * v x = cutSource K S f (a*v) x +
      ((K * diagonal (Real.sqrt ∘ cutActivation S F a)) *ᵥ
        (R *ᵥ ((Real.sqrt ∘ cutActivation S F a) * cutSource K S f (a*v)))) x := by
  have hw (i) (_ : i ∈ S) : (a*v) i = Real.sqrt (a i) * (((Real.sqrt ∘ a)*v) i) := by
    rw [Pi.mul_apply,Pi.mul_apply,Function.comp_apply,← mul_assoc,Real.mul_self_sqrt (ha i)]
  have hm := cut_matrix (f := f) (t := t) hfree hw (by
    intro i hi
    rw [Pi.mul_apply,Function.comp_apply,mul_left_comm,he i hi])
  rw [← projected_gram_row hR hm ho hv,← mulVec_mulVec,cut_diagonal hw,
    cut_source_row K f _ hx,he x hx]

end
end QuantumPercolation
