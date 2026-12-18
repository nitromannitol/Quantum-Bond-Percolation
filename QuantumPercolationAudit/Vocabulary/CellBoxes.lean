import Mathlib
import QuantumPercolationAudit.Vocabulary.Cells

/- Copied verbatim from `QuantumPercolation/CellBoxes.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb
variable {d : ℕ}

noncomputable def cellBox (n : Site d) (s : ℕ) : Finset (CellIndex d) :=
  (Fintype.piFinset (fun i => Finset.Ico (n i) (n i + s))) ×ˢ Finset.univ

theorem mem_cellBox (n : Site d) (s : ℕ) (x : CellIndex d) :
    x ∈ cellBox n s ↔ ∀ i, n i ≤ x.1 i ∧ x.1 i < n i + s := by
  simp [cellBox, Fintype.mem_piFinset]

noncomputable def centerBox (x : CellIndex d) (s : ℕ) :=
  cellBox (fun i => x.1 i - (s : ℤ) / 2) s

theorem mem_centerBox (x y : CellIndex d) (s : ℕ) :
    y ∈ centerBox x s ↔ ∀ i, -(s : ℤ) ≤ 2 * (y.1 i - x.1 i) ∧ 2 * (y.1 i - x.1 i) < s := by
  rw [centerBox, mem_cellBox]
  exact forall_congr' fun i => by omega

noncomputable def cellBall (x : CellIndex d) (r : ℕ) :=
  if r = 0 then {x} else cellBox (fun i => x.1 i - r) (2*r+1)

noncomputable def innerBoundary (Q : Finset (CellIndex d)) : Finset (CellIndex d) := by
  classical
  exact Q.filter fun x => ∃ y ∉ Q, cellDist x y = 1

end QuantumPercolation
