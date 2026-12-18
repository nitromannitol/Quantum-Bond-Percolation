import QuantumPercolation.Probability.ConditionalLayerCoins
import QuantumPercolation.Probability.ConditionalLayerHistory

/-! A layer whose field depends only on earlier originals can be
determined from the preceding paired word, including its earlier
mark coins. -/

namespace QuantumPercolation.FiniteLaw

variable {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [Module ℝ G]

omit [DecidableEq ι] in
theorem MarkLayers.repeatSiteCoins_succ (j : ℕ) (coins : ι → Bool) :
    repeatSiteCoins (j + 1) coins = (repeatSiteCoins j coins, coins) := by
  apply (wordEquivFin (ι → Bool) (j + 1)).injective
  funext i
  unfold repeatSiteCoins
  rw [Equiv.apply_symm_apply]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [wordEquivFin_apply_last]
  · rw [wordEquivFin_apply_castSucc, Equiv.apply_symm_apply]

/-- Run two choices with identical earlier fields and identical coins
on every possible offered site of the earlier layers. The recorded
marks and the next decision agree. -/
theorem MarkLayers.choiceAt_repeatSiteCoins_congr
    (R R' : MarkLayers ι G) (hU : R.untreated = R'.untreated)
    (hW : R.neighborhood = R'.neighborhood) (hδ : R.δ = R'.δ)
    (j : ℕ) (coins coins' : ι → Bool)
    (hfield : ∀ k ≤ j, ∀ marks, R.field k marks = R'.field k marks)
    (hcoin : ∀ k < j, ∀ marks g x,
      chooseLayerField (R.field k marks) (R.untreated k) marks R.δ_pos = some (g, x) →
      ∀ i ∈ R.offerSites k x, coins i = coins' i) :
    R.marksAfter j (repeatSiteCoins j coins) = R'.marksAfter j (repeatSiteCoins j coins') ∧
    R.choiceAt j (repeatSiteCoins j coins) = R'.choiceAt j (repeatSiteCoins j coins') := by
  have hchoose (k : ℕ) (hk : k ≤ j) (marks : Finset ι) :
      chooseLayerField (R.field k marks) (R.untreated k) marks R.δ_pos =
      chooseLayerField (R'.field k marks) (R'.untreated k) marks R'.δ_pos := by
    cases R
    cases R'
    simp_all only
  have hoffer (k : ℕ) (x : ι) : R.offerSites k x = R'.offerSites k x := by
    simp only [offerSites, hU, hW]
  have hp : ∀ k ≤ j, R.marksAfter k (repeatSiteCoins k coins) =
      R'.marksAfter k (repeatSiteCoins k coins') := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hkj : k ≤ j := by omega
      rw [repeatSiteCoins_succ, repeatSiteCoins_succ, marksAfter, marksAfter, ← ih hkj]
      cases hm : R.marksAfter k (repeatSiteCoins k coins) with
      | none => rfl
      | some marks =>
        change (match chooseLayerField (R.field k marks) (R.untreated k) marks R.δ_pos with
          | none => none
          | some (_, x) => some (marks ∪ (R.offerSites k x).filter (fun i => coins i = true))) =
          (match chooseLayerField (R'.field k marks) (R'.untreated k) marks R'.δ_pos with
          | none => none
          | some (_, x) => some (marks ∪ (R'.offerSites k x).filter (fun i => coins' i = true)))
        rw [← hchoose k hkj marks]
        cases hc : chooseLayerField (R.field k marks) (R.untreated k) marks R.δ_pos with
        | none => rfl
        | some gx =>
          obtain ⟨g, x⟩ := gx
          simp only [Option.some.injEq, ← hoffer k x]
          apply congrArg (marks ∪ ·)
          ext i
          simp only [Finset.mem_filter]
          exact and_congr_right fun hi => by rw [hcoin k (by omega) marks g x hc i hi]
  refine ⟨hp j le_rfl, ?_⟩
  unfold choiceAt
  rw [hp j le_rfl]
  cases R'.marksAfter j (repeatSiteCoins j coins') with
  | none => rfl
  | some marks => exact hchoose j le_rfl marks

/-- Extend a finite observed prefix to a whole word-indexed array.
The values outside the prefix will never affect a preceding layer. -/
noncomputable def prefixSamples (n m : ℕ) (w : Word (Bool × Bool) m) : Fin n → Bool × Bool :=
  fun i => if hi : i.val < m then wordEquivFin (Bool × Bool) m w ⟨i.val, hi⟩
    else (false, false)

theorem prefixSamples_wordPrefix (n m : ℕ) (hm : m ≤ n) (w : Word (Bool × Bool) n)
    (i : Fin n) (hi : i.val < m) :
    prefixSamples n m (wordPrefix m n hm w) i = wordEquivFin (Bool × Bool) n w i := by
  unfold prefixSamples wordPrefix
  rw [dif_pos hi, Equiv.apply_symm_apply]
  rfl

end QuantumPercolation.FiniteLaw
