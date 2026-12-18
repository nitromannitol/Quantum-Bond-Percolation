import QuantumPercolation.BoxRecord

/-! The two-box probability bound for the actual finite compression. -/

namespace QuantumPercolation
open Polynomial Set MeasureTheory
noncomputable section
variable {d : ℕ} (Q : Finset (CellIndex d))

def recordConfig (w : Finite.oddCellSet Q → Star d) : Config d :=
  fun b => let k := (starBondEquiv d).symm b
           if h : k.1 ∈ Finite.oddCellSet Q then w ⟨k.1,h⟩ k.2 else false

theorem recordConfig_rightInverse (w : Finite.oddCellSet Q → Star d) :
    bondBoxRecord (Finite.oddCellSet Q) (recordConfig Q w) = w := by
  funext i k
  change recordConfig Q w (starBondEquiv d (i.val,k)) = _
  simp [recordConfig,i.property]

def recordPolynomial (x : Q) (τ : ℝ) (w : Finite.oddCellSet Q → Star d) : ℝ[X] :=
  boxPolynomial (recordConfig Q w) Q x τ

theorem polynomial_of_record (x : Q) (τ : ℝ) (ω : Config d) :
    recordPolynomial Q x τ (bondBoxRecord (Finite.oddCellSet Q) ω) = boxPolynomial ω Q x τ :=
  boxPolynomial_congr _ _ _ (recordConfig_rightInverse _ _)

theorem measurable_boxPolynomial (x : Q) (τ : ℝ) {α : Type} [MeasurableSpace α]
    (g : ℝ[X] → α) : Measurable (fun ω => g (boxPolynomial ω Q x τ)) := by
  simp_rw [← polynomial_of_record]
  exact (measurable_of_countable (g ∘ recordPolynomial Q x τ)).comp (measurable_bondBoxRecord _)

theorem centered_pair_bound (p : unitInterval) (hd : 0 < d) {s : ℕ} (hs : 2 ≤ s)
    (x y : CellIndex d) (hxy : s ≤ cellDist x y) {a b m ε : ℝ} (hε : 0 ≤ ε)
    (hfix : ∀ w : CellIndex d, ∀ t ∈ Icc a b,
      (bondLaw d p).real {ω | t ∈ badBox ω w a b m s} ≤ ε) :
    (bondLaw d p).real {ω | (badBox ω x a b m s ∩ badBox ω y a b m s).Nonempty} ≤
      2 * ((2 * (2^(d-1) * s^d) : ℕ) + 1 : ℝ) * ε := by
  have hp : 0 < s := by omega
  simp only [badBox, dif_pos hp] at hfix ⊢
  have hdeg (w : CellIndex d) (z : Finite.oddCellSet (centerBox w s) → Star d) :
      (recordPolynomial (centerBox w s) ⟨w,center_mem w hp⟩ (boxThreshold m s) z).natDegree ≤
        2 * (2^(d-1) * s^d) := by
    refine (degree_boxPolynomial _ _ _ _).trans ?_
    rw [centerBox, card_cellBox _ _ hd]
  have ht := bondBox_polynomial_pair_bound p _ _
    (oddCellSet_disjoint (centerBox_disjoint x y hs hxy)) _ _ (a := a) (b := b)
    hε (hdeg x) (hdeg y)
  simp only [polynomial_of_record] at ht
  exact ht (hfix x) (hfix y)

end
end QuantumPercolation
