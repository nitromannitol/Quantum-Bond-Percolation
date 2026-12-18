import QuantumPercolation.BoxRate
import QuantumPercolation.Finite.CellIncidence
import QuantumPercolation.Probability.BernoulliBoxRecords

/-! Factorization of the actual box polynomial through its finite star record. -/

namespace QuantumPercolation
open LatticeProb Matrix
noncomputable section
variable {d : ℕ} (Q : Finset (CellIndex d))

theorem oddCellSet_disjoint {Q R : Finset (CellIndex d)} (h : Disjoint Q R) :
    Disjoint (Finite.oddCellSet Q) (Finite.oddCellSet R) := by
  exact (Finset.disjoint_map _).mpr h

theorem boxMatrix_gram (ω : Config d) (x y : Q) :
    (boxMatrix ω Q x y : ℂ) =
      ((Finite.configIncidence ω (Finite.oddCellSet Q)).transpose *
        Finite.configIncidence ω (Finite.oddCellSet Q)) (Finite.oddCellEquiv Q x) (Finite.oddCellEquiv Q y) := by
  rw [Finite.boxMatrix_eq_starGram, Matrix.submatrix_apply, ← Finite.starGram_map_int]
  let B := Finite.starIncidenceInt (Finite.oddCellSet Q) (Finite.configStars ω)
  change ((Int.castRingHom ℝ ((B.transpose * B) (Finite.oddCellEquiv Q x) (Finite.oddCellEquiv Q y))) : ℂ) =
    ((B.transpose.map (Int.castRingHom ℂ)) * B.map (Int.castRingHom ℂ))
      (Finite.oddCellEquiv Q x) (Finite.oddCellEquiv Q y)
  rw [← Matrix.map_mul]
  simp

theorem boxMatrix_congr {ω ω' : Config d}
    (h : bondBoxRecord (Finite.oddCellSet Q) ω = bondBoxRecord (Finite.oddCellSet Q) ω') :
    boxMatrix ω Q = boxMatrix ω' Q := by
  have he : Finite.configIncidence ω (Finite.oddCellSet Q) = Finite.configIncidence ω' (Finite.oddCellSet Q) := by
    ext i j
    have hj : Finite.configStars ω j.val = Finite.configStars ω' j.val := congrFun h j
    simp only [Finite.configIncidence, Matrix.map_apply, Finite.starIncidenceInt, hj]
  ext i j
  apply Complex.ofReal_injective
  rw [boxMatrix_gram, boxMatrix_gram, he]

theorem boxPolynomial_congr (x : Q) (τ : ℝ) {ω ω' : Config d}
    (h : bondBoxRecord (Finite.oddCellSet Q) ω = bondBoxRecord (Finite.oddCellSet Q) ω') :
    boxPolynomial ω Q x τ = boxPolynomial ω' Q x τ := by
  have he := boxMatrix_congr Q h
  unfold boxPolynomial boxPoles visible boxTrace extendedLevel boxLevel
  simp only [he]

end
end QuantumPercolation
