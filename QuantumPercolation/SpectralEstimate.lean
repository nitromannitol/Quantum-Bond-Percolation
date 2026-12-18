import QuantumPercolation.SpectralBoundary

/-! The one-box column estimate with both visible and removable poles. -/

namespace QuantumPercolation
open Set
open scoped Topology

variable {β ι κ : Type} [Fintype β] {s : Finset ℝ} {v : ℝ → β → ℝ}
  {a b τ : ℝ} {f : ℝ → ℂ}

theorem grouped_multiplier_le (hτ : 0 ≤ τ) (hv : ∀ t ∈ s, ∃ i, v t i ≠ 0)
    (hf : Admissible (Icc a b \ polynomialBad a b (boundaryPolynomial s v τ)) f)
    (j : β) (z : ℝ) :
    ‖∑ t : s, (v t.val j : ℂ) * poleQuotient f t.val z‖ ≤ τ := by
  by_cases hz : f z = 0
  · simpa [poleQuotient,hz] using hτ
  have hm : z ∈ Icc a b \ polynomialBad a b (boundaryPolynomial s v τ) :=
    by_contra fun h => hz (hf.2.2 z h)
  have hn : z ∉ s := fun h => hm.2 ⟨hm.1,(strict_at_visible_pole s v h (hv z h) τ).le⟩
  have hlt : (boundaryPolynomial s v τ).eval z < 0 :=
    lt_of_not_ge fun h => hm.2 ⟨hm.1,h⟩
  have hs := lt_of_not_ge (mt (boundaryPolynomial_regular s v hn τ).mpr hlt.not_ge)
  have hj : (boundaryColumn s v z j) ^ 2 ≤ τ ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun i => (boundaryColumn s v z i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)) hs.le
  have he : (∑ t : s, (v t.val j : ℂ) * poleQuotient f t.val z) =
      f z * (boundaryColumn s v z j : ℂ) := by
    rw [boundaryColumn, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_attach s]
    apply Finset.sum_congr rfl
    intro i _
    rw [poleQuotient, Complex.ofReal_div, Complex.ofReal_sub]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.2.1 z)).trans
    (abs_le_of_sq_le_sq hj hτ)

theorem Resolution.boundary_error [Fintype κ] {T : Waves ι →L[ℂ] Waves ι}
    (S : Resolution T) (p : s → Waves ι) (q : κ → Waves ι) (l : κ → ℝ)
    (B : β → Waves ι) (hτ : 0 ≤ τ) (hv : ∀ t ∈ s, ∃ i, v t i ≠ 0)
    (hp : ∀ i : s, T (p i) - (i.val : ℂ) • p i = ∑ j, (v i.val j : ℂ) • B j)
    (hq : ∀ i, T (q i) = (l i : ℂ) • q i)
    (hf : Admissible (Icc a b \ polynomialBad a b (boundaryPolynomial s v τ)) f) :
    ‖S.apply f hf.bounded ((∑ i, p i) + ∑ i, q i) -
      ((∑ i : s, f i.val • p i) + ∑ i, f (l i) • q i)‖ ≤ ∑ j, τ * ‖B j‖ := by
  have hz (i : s) : ∀ᶠ z in 𝓝 i.val, f z = 0 :=
    vanishes_near_visible i.property (hv _ i.property) hf
  have he : S.apply f hf.bounded (∑ i, q i) = ∑ i, f (l i) • q i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => S.eigen f _ (q i) (l i) (hq i)
  rw [map_add, he, add_sub_add_right_eq_sub, S.visible_column Subtype.val p
    (fun i j => (v i.val j : ℂ)) B hp hf.bounded hz]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  exact ContinuousLinearMap.le_of_opNorm_le _ (S.norm_le _ _ _ (grouped_multiplier_le hτ hv hf j)) _

end QuantumPercolation
