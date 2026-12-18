import QuantumPercolation.Cells

/-! Cell labels, half-open boxes and the maximum metric from §§2.1, 3.1. -/

namespace QuantumPercolation
open LatticeProb
variable {d : ℕ}

theorem oddLabel_card (hd : 0 < d) : Fintype.card (OddLabel d) = 2 ^ (d-1) := by
  cases d with
  | zero => omega
  | succ n =>
    let tail : OddLabel (n+1) → (Fin n → Fin 2) := fun σ i => σ.val i.succ
    have hinj : Function.Injective tail := by
      intro σ τ h
      have hs := σ.property
      have ht := τ.property
      simp only [IsOddSite, Fin.sum_univ_succ, bits] at hs ht
      have hsum : (∑ i : Fin n, ((σ.val i.succ).val : ℤ)) =
          ∑ i : Fin n, ((τ.val i.succ).val : ℤ) :=
        Finset.sum_congr rfl fun i _ => congrArg (fun j : Fin 2 => (j.val : ℤ)) (congrFun h i)
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun k => congrFun h k) i
      apply Fin.ext
      omega
    have hsurj : Function.Surjective tail := by
      intro f
      let b : Fin 2 := ⟨(1 - (∑ i : Fin n, ((f i).val : ℤ)) % 2).toNat, by omega⟩
      let σ : Fin (n+1) → Fin 2 := Fin.cons b f
      have hs : IsOddSite (bits σ) := by
        simp only [IsOddSite, Fin.sum_univ_succ, bits, σ, Fin.cons_zero, Fin.cons_succ, b]
        omega
      exact ⟨⟨σ,hs⟩,by funext i; simp [tail, σ]⟩
    rw [Fintype.card_congr (Equiv.ofBijective tail ⟨hinj,hsurj⟩)]
    simp

theorem latticeDist_triangle (x y z : Site d) :
    latticeDist x z ≤ latticeDist x y + latticeDist y z := by
  apply (latticeDist_le_iff _ _ _).mpr
  intro i
  have h := (latticeDist_le_iff x y _).mp le_rfl i
  have h' := (latticeDist_le_iff y z _).mp le_rfl i
  omega

@[simp] theorem cellDist_self (x : CellIndex d) : cellDist x x = 0 := by
  simp [cellDist, latticeDist]

theorem latticeDist_comm (x y : Site d) : latticeDist x y = latticeDist y x := by
  apply le_antisymm <;> apply (latticeDist_le_iff _ _ _).mpr <;> intro i
  · have h := (latticeDist_le_iff y x _).mp le_rfl i
    omega
  · have h := (latticeDist_le_iff x y _).mp le_rfl i
    omega

theorem cellDist_comm (x y : CellIndex d) : cellDist x y = cellDist y x := by
  rw [cellDist, cellDist, latticeDist_comm]
  by_cases h : x = y
  · subst y; rfl
  · simp [h,Ne.symm h]

theorem cellDist_triangle (x y z : CellIndex d) :
    cellDist x z ≤ cellDist x y + cellDist y z := by
  have h := latticeDist_triangle x.1 y.1 z.1
  unfold cellDist
  split_ifs <;> first | omega | grind

noncomputable def cellBox (n : Site d) (s : ℕ) : Finset (CellIndex d) :=
  (Fintype.piFinset (fun i => Finset.Ico (n i) (n i + s))) ×ˢ Finset.univ

theorem mem_cellBox (n : Site d) (s : ℕ) (x : CellIndex d) :
    x ∈ cellBox n s ↔ ∀ i, n i ≤ x.1 i ∧ x.1 i < n i + s := by
  simp [cellBox, Fintype.mem_piFinset]

theorem card_cellBox (n : Site d) (s : ℕ) (hd : 0 < d) :
    (cellBox n s).card = 2 ^ (d-1) * s ^ d := by
  simp [cellBox, Int.card_Ico, oddLabel_card hd, mul_comm]

noncomputable def centerBox (x : CellIndex d) (s : ℕ) :=
  cellBox (fun i => x.1 i - (s : ℤ) / 2) s

theorem mem_centerBox (x y : CellIndex d) (s : ℕ) :
    y ∈ centerBox x s ↔ ∀ i, -(s : ℤ) ≤ 2 * (y.1 i - x.1 i) ∧ 2 * (y.1 i - x.1 i) < s := by
  rw [centerBox, mem_cellBox]
  exact forall_congr' fun i => by omega

theorem centerBox_disjoint (x y : CellIndex d) {s : ℕ} (hs : 2 ≤ s)
    (h : s ≤ cellDist x y) : Disjoint (centerBox x s) (centerBox y s) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  have hlt : latticeDist x.1 y.1 ≤ s - 1 := by
    rw [latticeDist_le_iff]
    intro i
    have h₁ := (mem_centerBox _ _ _).mp hx i
    have h₂ := (mem_centerBox _ _ _).mp hy i
    omega
  unfold cellDist at h
  split at h <;> omega

noncomputable def cellBall (x : CellIndex d) (r : ℕ) :=
  if r = 0 then {x} else cellBox (fun i => x.1 i - r) (2*r+1)

theorem mem_cellBall {x y : CellIndex d} {r : ℕ} (hr : 1 ≤ r) :
    y ∈ cellBall x r ↔ cellDist x y ≤ r := by
  rw [cellBall, if_neg (by omega : r ≠ 0), mem_cellBox, cellDist, max_le_iff, latticeDist_le_iff,
    and_iff_left (by split <;> omega)]
  exact forall_congr' fun i => by omega

theorem card_cellBall (x : CellIndex d) (r : ℕ) (hd : 0 < d) (hr : 1 ≤ r) :
    (cellBall x r).card = 2 ^ (d-1) * (2*r+1) ^ d := by
  rw [cellBall, if_neg (by omega : r ≠ 0), card_cellBox _ _ hd]

noncomputable def innerBoundary (Q : Finset (CellIndex d)) : Finset (CellIndex d) := by
  classical
  exact Q.filter fun x => ∃ y ∉ Q, cellDist x y = 1

theorem mem_innerBoundary (Q : Finset (CellIndex d)) (x : CellIndex d) :
    x ∈ innerBoundary Q ↔ x ∈ Q ∧ ∃ y ∉ Q, cellDist x y = 1 := by
  classical
  simp [innerBoundary]

theorem center_boundary_distance {x y : CellIndex d} {s : ℕ}
    (hy : y ∈ innerBoundary (centerBox x s)) : s ≤ 2 * cellDist x y + 2 := by
  obtain ⟨_,z,hz,h⟩ := (mem_innerBoundary _ _).mp hy
  have hle := cellDist_triangle x y z
  by_contra! hlt
  apply hz
  rw [mem_centerBox]
  intro i
  have hd := (latticeDist_le_iff x.1 z.1 (cellDist x z)).mp (le_max_left _ _) i
  omega

end QuantumPercolation
