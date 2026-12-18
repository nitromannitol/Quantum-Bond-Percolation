import QuantumPercolation.BadIntervals
import QuantumPercolation.Probability.MultiplierCalculus

/-! The actual boundary resolvent and the exact grouped column identity of §3.2. -/
namespace QuantumPercolation
open Set
open scoped Topology
variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d)) (x : Q)
  {a b τ : ℝ} {f : ℝ → ℂ}

theorem box_bad_iff (z : ℝ) :
    z ∈ polynomialBad a b (boxPolynomial ω Q x τ) ↔ z ∈ Icc a b ∧
      (z ∈ boxPoles ω Q x ∨ τ^2 ≤ ∑ j,
        (boundaryColumn (boxPoles ω Q x) (boxTrace ω Q x) z j)^2) := by
  classical
  unfold polynomialBad boxPolynomial
  rw [mem_setOf_eq]
  by_cases hz : z ∈ boxPoles ω Q x
  · have ht := strict_at_visible_pole _ (boxTrace ω Q x) hz (Finset.mem_filter.mp hz).2 τ
    simp [hz,ht.le]
  simp only [hz,false_or,boundaryPolynomial_regular _ _ hz]

theorem box_column_identity (S : Resolution (cellOperator ω))
    (hf : Admissible (Icc a b \ polynomialBad a b (boxPolynomial ω Q x τ)) f) :
    ∃ hg : ∀ j, BorelBounded (fun z =>
      f z * (boundaryColumn (boxPoles ω Q x) (boxTrace ω Q x) z j : ℂ)),
    S.apply f hf.bounded (delta x.val) - finiteColumn ω Q x f =
      ∑ j, S.apply _ (hg j) (exteriorColumn ω Q j.val) := by
  classical
  let s := boxPoles ω Q x
  let v := boxTrace ω Q x
  have hz (i : s) : ∀ᶠ z in 𝓝 i.val, f z = 0 :=
    vanishes_near_visible (v := v) i.property (Finset.mem_filter.mp i.property).2 hf
  have he (j : innerBoundary Q) :
      (fun z => f z * (boundaryColumn s v z j : ℂ)) =
        fun z => ∑ i : s, (v i.val j:ℂ) * poleQuotient f i.val z := by
    funext z
    rw [boundaryColumn,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_attach s]
    apply Finset.sum_congr rfl
    intro i _
    rw [poleQuotient,Complex.ofReal_div,Complex.ofReal_sub]
    ring
  have hg (j) : BorelBounded (fun z => f z * (boundaryColumn s v z j : ℂ)) := by
    rw [he]
    exact BorelBounded.weightedSum Finset.univ (fun i : s => (v i.val j:ℂ))
      (fun i => poleQuotient f i.val) (fun i _ => quotient_bounded hf.bounded (hz i))
  refine ⟨hg,?_⟩
  have hr : S.apply f hf.bounded (∑ i : removable ω Q x, extendedLevel ω Q x i.val) =
      ∑ i : removable ω Q x, f i.val • extendedLevel ω Q x i.val := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => S.eigen _ _ _ _ (removable_eigen ω Q x i.property)
  rw [← sum_extendedLevel ω Q x,finiteColumn,
    ← split_extendedLevel ω Q x (fun t => f t • extendedLevel ω Q x t),
    map_add,hr,add_sub_add_right_eq_sub]
  rw [S.visible_column Subtype.val (fun i : s => extendedLevel ω Q x i.val)
    (fun i j => (v i.val j:ℂ)) (fun j => exteriorColumn ω Q j.val)
    (fun i => extendedLevel_residual ω Q x i.val) hf.bounded hz]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun T : Waves (CellIndex d) →L[ℂ] Waves (CellIndex d) =>
      T (exteriorColumn ω Q j.val)) (S.apply_congr _ _ (he j).symm)

end QuantumPercolation
