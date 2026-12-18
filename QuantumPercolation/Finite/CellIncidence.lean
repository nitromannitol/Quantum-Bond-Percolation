import QuantumPercolation.CellMatrix
import QuantumPercolation.Finite.LatticeRealization

/-! The odd-site incidence matrix and the compressed operator on the
equivalent set of cell-label pairs have the same real matrix. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix ContinuousLinearMap
open scoped Matrix

variable {d : ℕ}

/-- The odd sites in a finite cell set. -/
def oddCellSet (Q : Finset (CellIndex d)) : Finset (OddSite d) :=
  Q.map (cellEquiv d).toEmbedding

/-- Reindex the finite odd box from cell labels to lattice sites. -/
def oddCellEquiv (Q : Finset (CellIndex d)) : Q ≃ oddCellSet Q where
  toFun x := ⟨cellEquiv d x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨(cellEquiv d).symm y.val, by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.property
    change cellEquiv d x = y.val at hxy
    rw [← hxy, (cellEquiv d).symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext ((cellEquiv d).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((cellEquiv d).apply_symm_apply y.val)

theorem card_oddCellSet (Q : Finset (CellIndex d)) : (oddCellSet Q).card = Q.card :=
  Finset.card_map _

private theorem extendOdd_single (Q : Finset (OddSite d)) (y : Q) :
    extendOdd Q (Pi.single y 1) = ⇑(delta y.val.val) := by
  let e : Q → Site d := fun x => x.val.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
  funext z
  change Function.extend e (Pi.single y 1) 0 z = delta (e y) z
  by_cases hz : z ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hz
    rw [he.extend_apply]
    simp [delta, Pi.single_apply, he.eq_iff]
  · have hyz : z ≠ e y := fun h => hz ⟨y, h.symm⟩
    rw [Function.extend_apply' _ _ _ hz]
    simp [delta, hyz]

private theorem configIncidence_gram_apply (ω : Config d) (Q : Finset (OddSite d)) (x y : Q) :
    ((configIncidence ω Q).transpose * configIncidence ω Q) x y =
      (gram (starIncidence Q (configStars ω)) x y : ℂ) := by
  let B := starIncidenceInt Q (configStars ω)
  change ((B.transpose.map (Int.castRingHom ℂ)) * (B.map (Int.castRingHom ℂ))) x y =
    (((B.transpose.map (Int.castRingHom ℝ)) * (B.map (Int.castRingHom ℝ))) x y : ℂ)
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  exact (Complex.ofReal_intCast ((B.transpose * B) x y)).symm

/-- The lead's real box matrix is the Gram matrix of the open bonds on
the same box after reindexing its odd columns. -/
theorem boxMatrix_eq_starGram (ω : Config d) (Q : Finset (CellIndex d)) :
    boxMatrix ω Q = (gram (starIncidence (oddCellSet Q) (configStars ω))).submatrix
      (oddCellEquiv Q) (oddCellEquiv Q) := by
  ext x y
  apply Complex.ofReal_injective
  rw [boxMatrix_entry, boxOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, collectSites_apply, extendSites_delta,
    cellOperator_apply, extendSites_delta]
  change adjacency ω (adjacency ω ⇑(delta ((oddCellEquiv Q y).val.val))) (oddCellEquiv Q x).val.val =
    (gram (starIncidence (oddCellSet Q) (configStars ω)) (oddCellEquiv Q x) (oddCellEquiv Q y) : ℂ)
  rw [← extendOdd_single (oddCellSet Q), adjacency_square_odd_eq_configIncidence, Matrix.mulVec_single_one]
  exact configIncidence_gram_apply ω (oddCellSet Q) (oddCellEquiv Q x) (oddCellEquiv Q y)

end QuantumPercolation.Finite
