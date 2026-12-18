import QuantumPercolation.CellBoxes

/-! Surface area bound for the inner cell boundary. -/

namespace QuantumPercolation
open LatticeProb
variable {d : ℕ}

private theorem shell_bound (k s : ℕ) (hs : 2 ≤ s) :
    s ^ k ≤ (s-2) ^ k + (2*k) * s ^ (k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ k =>
      have h : (s-2) ^ (k+1) ≤ s ^ (k+1) :=
        Nat.pow_le_pow_left (Nat.sub_le _ _) _
      have he : s - 2 + 2 = s := Nat.sub_add_cancel hs
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc
        _ = s ^ (k+1) * s := pow_succ s (k+1)
        _ ≤ ((s-2) ^ (k+1) + 2 * (k+1) * s ^ k) * s := Nat.mul_le_mul_right _ ih
        _ = (s-2) ^ (k+1) * (s-2) + 2 * (s-2) ^ (k+1) + 2 * (k+1) * s ^ (k+1) := by
          rw [add_mul, mul_assoc (2 * (k+1)), ← pow_succ, mul_comm 2 ((s-2) ^ (k+1)), ← mul_add, he]
        _ ≤ _ := by
          rw [pow_succ (s-2) (k+1)]
          nlinarith

theorem card_innerBoundary_cellBox (n : Site d) {s : ℕ} (hd : 0 < d) (hs : 2 ≤ s) :
    (innerBoundary (cellBox n s)).card ≤ 2^(d-1) * (2*d) * s^(d-1) := by
  let Q := cellBox n s
  let R := cellBox (fun i => n i + 1) (s - 2)
  have hr : R ⊆ Q := by
    intro x hx
    apply (mem_cellBox _ _ _).mpr
    intro i
    have hi := (mem_cellBox _ _ _).mp hx i
    omega
  have hb : innerBoundary Q ⊆ Q \ R := by
    intro x hx
    obtain ⟨hx,y,hy,hxy⟩ := (mem_innerBoundary _ _).mp hx
    refine Finset.mem_sdiff.mpr ⟨hx, fun h => hy ?_⟩
    apply (mem_cellBox _ _ _).mpr
    intro i
    have hi := (mem_cellBox _ _ _).mp h i
    have hdist := (latticeDist_le_iff x.1 y.1 (cellDist x y)).mp (le_max_left _ _) i
    omega
  refine (Finset.card_le_card hb).trans ?_
  rw [Finset.card_sdiff_of_subset hr, Nat.sub_le_iff_le_add]
  unfold Q R
  rw [card_cellBox _ _ hd, card_cellBox _ _ hd, mul_assoc, ← mul_add, add_comm]
  exact Nat.mul_le_mul_left _ (shell_bound d s hs)

end QuantumPercolation
