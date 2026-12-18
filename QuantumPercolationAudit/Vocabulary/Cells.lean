import Mathlib
import QuantumPercolationAudit.Vocabulary.Parity

/- Copied verbatim from `QuantumPercolation/Cells.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb
variable {d : ℕ}

def bits (σ : Fin d → Fin 2) : Site d := fun i => (σ i).val

abbrev OddLabel (d : ℕ) := {σ : Fin d → Fin 2 // IsOddSite (bits σ)}
abbrev CellIndex (d : ℕ) := Site d × OddLabel d

theorem odd_double_add (x y : Site d) :
    IsOddSite (2 • x + y) ↔ IsOddSite y := by
  simp only [IsOddSite, two_smul, Pi.add_apply, Finset.sum_add_distrib]
  omega

def siteOfCell (a : CellIndex d) : OddSite d :=
  ⟨2 • a.1 + bits a.2.val, (odd_double_add _ _).mpr a.2.property⟩

theorem siteOfCell_apply (a : CellIndex d) (i : Fin d) :
    (siteOfCell a).val i = 2 * a.1 i + (a.2.val i).val := by
  simp [siteOfCell, bits, two_smul, two_mul]

def cellEquiv (d : ℕ) : CellIndex d ≃ OddSite d where
  toFun := siteOfCell
  invFun x :=
    let n : Site d := fun i => x.val i / 2
    let σ : Fin d → Fin 2 := fun i => ⟨(x.val i % 2).toNat, by omega⟩
    have h : 2 • n + bits σ = x.val := by
      funext i
      simp only [two_smul, Pi.add_apply, n, bits, σ]
      omega
    (n, ⟨σ, (odd_double_add n _).mp (h.symm ▸ x.property : IsOddSite (2 • n + bits σ))⟩)
  left_inv := by
    intro a
    apply Prod.ext
    · funext i
      dsimp only
      rw [siteOfCell_apply]
      omega
    · apply Subtype.ext
      funext i
      apply Fin.ext
      dsimp only
      rw [siteOfCell_apply]
      omega
  right_inv := by
    intro x
    apply Subtype.ext
    funext i
    rw [siteOfCell_apply]
    dsimp only
    omega

def latticeDist (x y : Site d) : ℕ := Finset.univ.sup fun i => (x i - y i).natAbs

def cellDist (a b : CellIndex d) : ℕ :=
  max (latticeDist a.1 b.1) (if a = b then 0 else 1)

end QuantumPercolation
