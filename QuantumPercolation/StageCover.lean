import QuantumPercolation.StageEvents

/-! A parent failure forces nonreadiness or a change in one of two strict counts. -/

namespace QuantumPercolation
open LatticeProb Finite Filter
variable {d : ℕ}

def gapFailed (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n s : ℕ) (c : Site d) :
    Set (CellSample d) :=
  {w | let b := fun i => (w i).2
       let a := fun i => (w i).1
       let C := cellBox c s
       let F := activationFrozenStage L m z b a n
       ¬ parentGap (oddCellSet C) (fun x => b ((cellEquiv d).symm x))
         (testOccupied C F a) (testFree C F) (L n) z}

theorem eventually_gap_cover (hd : 2 ≤ d) {mstar : ℝ} (hmstar : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ), L n = h →
      h ^ scalePower d ≤ L (n+1) → L (n+1) ≤ 2 * h ^ scalePower d →
      1 ≤ z → mstar ≤ m (n+1) → m n ≤ 1 → m (n+1) = m n - rateLoss h →
      (∀ (b : CellIndex d → Star d) a i, diameterBound (activationFrozenStage L m z b a i) (L i)) →
      ∃ lo hi : ℝ, Transcendental ℚ lo ∧ Transcendental ℚ hi ∧
        lo ∈ testWindow h z ∧ hi ∈ testWindow h z ∧
        ∀ s ∈ Finset.Icc (L (n+1)) (100*L (n+1)), ∀ c : Site d,
          stageFailed L m z (n+1) s c ∪ gapFailed L m z (n+1) s c ⊆ notReady L m z n s c ∪
            (countFailure L m z n s c lo ∪ countFailure L m z n s c hi) := by
  filter_upwards [eventually_tested_parent hd hmstar,eventually_ge_atTop 1] with h hparent hh
  intro L m z n hn hl hu hz hmin hmax hstep hdiam
  subst h
  have hL : 1 ≤ L (n+1) := (one_le_pow₀ hh).trans hl
  obtain ⟨lo,hi,ho,hi',hlo,hhi,hp⟩ := hparent _ hl hu z hz
  refine ⟨lo,hi,ho,hi',hlo,hhi,?_⟩
  intro s hs c w hw
  by_cases hn : w ∈ notReady L m z n s c
  · exact Or.inl hn
  right
  by_contra hf
  obtain ⟨hs₀,hs₁⟩ := Finset.mem_Icc.mp hs
  let b := fun i => (w i).2
  let a := fun i => (w i).1
  let V := activationBadSites L m z b a n
  let G := exceptionalSites (cellBox c s) V
  let F := activationFrozenStage L m z b a n
  let F' := activationFrozenStage L m z b a (n+1)
  obtain ⟨hG,hsize,hball⟩ := ready_parent (h := L n) c (hL.trans hs₀) hL V F (le_of_not_gt hn)
  have hsub := activationFrozenStage_mono L m z b a (Nat.le_succ n)
  have hball' : ∀ g ∈ G, ∀ x, (cellDist g x : ℝ) ≤ (L (n+1) : ℝ)^(13/20:ℝ) → x ∈ F' := by
    unfold F'
    rw [activationFrozenStage_succ]
    exact hball
  have test := hp c s hs₀ hs₁ G hG hsize b a F F' hsub (hdiam b a n)
    (hdiam b a (n+1)) hball' (m n) (hstep ▸ hmin) hmax
    (fun i hc hv => mem_exceptionalSites.mpr ⟨hc,hv⟩)
  suffices h : G.Nonempty → ∀ t ∈ ({lo,hi} : Set ℝ),
      countsMatch (cellBox c s) (fun i => b ((cellEquiv d).symm i))
        (parentIntermediateFrozen F G (L n^(d+1))) a t by
    rcases hw with hw|hw
    · apply hw.2.2
      rw [hstep]
      exact (test h).1
    exact hw (test h).2
  intro hg t ht
  by_contra hc
  rcases Set.mem_insert_iff.mp ht with rfl|ht
  · exact hf (Or.inl ⟨hn,hg,hc⟩)
  · obtain rfl := Set.mem_singleton_iff.mp ht
    exact hf (Or.inr ⟨hn,hg,hc⟩)

theorem eventually_stage_cover (hd : 2 ≤ d) {mstar : ℝ} (hmstar : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, ∀ (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ), L n = h →
      h ^ scalePower d ≤ L (n+1) → L (n+1) ≤ 2 * h ^ scalePower d →
      1 ≤ z → mstar ≤ m (n+1) → m n ≤ 1 → m (n+1) = m n - rateLoss h →
      (∀ (b : CellIndex d → Star d) a i, diameterBound (activationFrozenStage L m z b a i) (L i)) →
      ∃ lo hi : ℝ, Transcendental ℚ lo ∧ Transcendental ℚ hi ∧
        lo ∈ testWindow h z ∧ hi ∈ testWindow h z ∧
        ∀ s ∈ Finset.Icc (L (n+1)) (100*L (n+1)), ∀ c : Site d,
          stageFailed L m z (n+1) s c ⊆ notReady L m z n s c ∪
            (countFailure L m z n s c lo ∪ countFailure L m z n s c hi) := by
  filter_upwards [eventually_gap_cover hd hmstar] with h hh
  intro L m z n hn hl hu hz hmin hmax hstep hdiam
  obtain ⟨lo,hi,ho,hi',hlo,hhi,hc⟩ := hh L m z n hn hl hu hz hmin hmax hstep hdiam
  exact ⟨lo,hi,ho,hi',hlo,hhi,fun s hs c _ hw => hc s hs c (Or.inl hw)⟩

end QuantumPercolation
