import QuantumPercolation.ColumnCounts

/-! A failure after redrawing is detected by the two extreme count completions. -/
namespace QuantumPercolation
open LatticeProb Finite FiniteLaw
variable {d : ℕ}

theorem prob_redrawFailure_le (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n s : ℕ) (c : Site d)
    (t : ℝ) (w : CellSample d) (P : FiniteLaw (oddCellSet (cellBox c s) → Bool))
    {ε : ℝ} (hε : 0 ≤ ε) (hs : L (n+1) ≤ s) (hL : 1 ≤ L (n+1))
    (hb : let a := fun i => (w i).1
          let C := cellBox c s
          let F := frozenCells L m z n w
          let G := exceptionalSites C (badCells L m z n w)
          let ρ := L n ^ (d+1)
          let E := redrawCols C F G
          let J := restoredCols C F G a
          let B := starIncidence (oddCellSet C) (fun i => (w ((cellEquiv d).symm i)).2)
          let R := B.submatrix id (fun i : J => i.val)
          let count := fun v : oddCellSet C → Bool => restoredBitCount B R t
            (fun i => if i ∈ E then v i else fixedCols C F a i)
          ∀ hG : G.Nonempty, G ⊆ C → G.card ≤ ρ^16 →
            let seen := seenCols C F G hG ρ
            P.prob (fun v => count (fillFree seen v true) ≠ count (fillFree seen v false)) ≤ ε) :
    P.prob (fun v => redrawSample L m z n (cellBox c s) w v ∈ countFailure L m z n s c t) ≤ ε := by
  classical
  let C := cellBox c s
  let F := frozenCells L m z n w
  let G := exceptionalSites C (badCells L m z n w)
  let b := fun i => (w ((cellEquiv d).symm i)).2
  let a := fun i => (w i).1
  let ρ := L n ^ (d+1)
  have hf (v : oddCellSet C → Bool)
      (hv : redrawSample L m z n C w v ∈ countFailure L m z n s c t) :
      w ∉ notReady L m z n s c ∧ G.Nonempty ∧
        ¬ countsMatch C b (parentIntermediateFrozen F G ρ)
          (fun i => (redrawSample L m z n C w v i).1) t := by
    let w' := redrawSample L m z n C w v
    obtain ⟨he,hb'⟩ := refreshed_records L m z n C w
      (Function.extend (columnCell C) v (fun _ => false))
    change frozenCells L m z n w' = F at he
    change badCells L m z n w' = badCells L m z n w at hb'
    change (¬ (ρ^16 : ℕ) < (badCells L m z n w' ∩ parentPlusBox c s (L (n+1))).encard) ∧ _ at hv
    obtain ⟨hr,hg,hn⟩ := hv
    change (exceptionalSites C (badCells L m z n w')).Nonempty at hg
    change ¬ countsMatch C b (parentIntermediateFrozen (frozenCells L m z n w')
      (exceptionalSites C (badCells L m z n w')) ρ) (fun i => (w' i).1) t at hn
    rw [hb'] at hr hg hn
    rw [he] at hn
    exact ⟨hr,hg,hn⟩
  by_cases hx : ∃ v, redrawSample L m z n C w v ∈ countFailure L m z n s c t
  · obtain ⟨v,hv⟩ := hx
    obtain ⟨hr,hg,_⟩ := hf v hv
    obtain ⟨hgc,hk,_⟩ := ready_parent (h := L n) c (hL.trans hs) hL
      (badCells L m z n w) F (le_of_not_gt hr)
    refine le_trans (P.prob_mono ?_) (hb hg hgc hk)
    intro u hu he
    exact (hf u hu).2.2 (restored_counts_match C F G a hg ρ u _ b t
      (redrawSample_bit C L m z n w u) he)
  · push Not at hx
    unfold C at hx
    simp [prob,expect,hx,hε]

end QuantumPercolation
