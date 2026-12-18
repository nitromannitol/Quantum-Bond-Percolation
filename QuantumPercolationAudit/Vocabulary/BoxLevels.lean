import Mathlib
import QuantumPercolationAudit.Vocabulary.CellMatrix

/- Copied verbatim from `QuantumPercolation/BoxLevels.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)

def levels : Finset ℝ := Finset.univ.image hM.eigenvalues

def levelVector (u : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  ∑ i ∈ Finset.univ.filter (fun i => hM.eigenvalues i = t),
    (hM.eigenvectorBasis.repr u i) • hM.eigenvectorBasis i

variable {d : ℕ} (ω : Config d) (Q : Finset (CellIndex d)) (x : Q)

def boxLevel (t : ℝ) : Waves Q :=
  asWave (levelVector (boxMatrix_symmetric ω Q) (EuclideanSpace.single x 1) t)

end
end QuantumPercolation
