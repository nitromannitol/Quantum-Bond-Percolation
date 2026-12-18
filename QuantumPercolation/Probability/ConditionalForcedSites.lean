import QuantumPercolation.Probability.ConditionalLayerRank
import QuantumPercolation.Probability.CountingStripExposure
import QuantumPercolation.ActivationPath

/-! The two forced words differ exactly on the selected marks and on
the two extreme tail completions. -/

namespace QuantumPercolation.FiniteLaw

theorem wordEquivFin_apply_last {γ : Type*} (n : ℕ) (w : Word γ (n + 1)) :
    wordEquivFin γ (n + 1) w (Fin.last n) = w.2 := by
  change @Fin.snoc n (fun _ => γ) (wordEquivFin γ n w.1) w.2 (Fin.last n) = _
  exact Fin.snoc_last _ _

theorem wordEquivFin_apply_castSucc {γ : Type*} (n : ℕ) (w : Word γ (n + 1)) (i : Fin n) :
    wordEquivFin γ (n + 1) w i.castSucc = wordEquivFin γ n w.1 i := by
  change @Fin.snoc n (fun _ => γ) (wordEquivFin γ n w.1) w.2 i.castSucc = _
  exact Fin.snoc_castSucc _ _ _

/-- A coordinate is marked exactly when it was offered at its actual
prefix and its own coin was successful. -/
def wordMarked (offer : Offer) (n : ℕ) (w : Word (Bool × Bool) n) (i : Fin n) : Prop :=
  offer i.val (wordPrefix i.val n i.isLt.le w) = true ∧
    (wordEquivFin (Bool × Bool) n w i).2 = true

/-- The forced output reads the original bit at unmarked positions and
the chosen forced value at marked positions. -/
theorem forcedWord_apply (offer : Offer) (ell : Bool) (n : ℕ) (w : Word (Bool × Bool) n)
    (i : Fin n) :
    wordEquivFin Bool n (forcedWord offer ell n w) i =
      @ite Bool (wordMarked offer n w i) (Classical.propDecidable _) ell
        (wordEquivFin (Bool × Bool) n w i).1 := by
  classical
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hp : wordMarked offer (n + 1) w (Fin.last n) ↔
          offer n w.1 = true ∧ w.2.2 = true := by
        unfold wordMarked
        change offer n (wordPrefix n (n + 1) (by omega) w) = true ∧
          (wordEquivFin (Bool × Bool) (n + 1) w (Fin.last n)).2 = true ↔ _
        rw [wordPrefix_succ (le_refl n), wordPrefix_self, wordEquivFin_apply_last]
      rw [forcedWord, wordEquivFin_apply_last, wordEquivFin_apply_last, propext hp]
      cases ho : offer n w.1 <;> cases hc : w.2.2 <;> simp [forceBit, hc]
    · rw [forcedWord, wordEquivFin_apply_castSucc]
      have hp : wordMarked offer (n + 1) w j.castSucc ↔ wordMarked offer n w.1 j := by
        unfold wordMarked
        change offer j.val (wordPrefix j.val (n + 1) (by omega) w) = true ∧
          (wordEquivFin (Bool × Bool) (n + 1) w j.castSucc).2 = true ↔ _
        rw [wordPrefix_succ (Nat.le_of_lt j.isLt), wordEquivFin_apply_castSucc]
      rw [propext hp, wordEquivFin_apply_castSucc]
      exact ih w.1 j

end QuantumPercolation.FiniteLaw

namespace QuantumPercolation

open FiniteLaw Finite

variable {ι : Type} [DecidableEq ι]

/-- Convert the Boolean frozen and free activation to its real value. -/
def bitActivation (b : Bool) : ℝ := if b then 1 else 0

/-- The actually marked sites in the spatial strip. -/
noncomputable def wordMarkedSites (strip : Finset ι) {n : ℕ} (order : Fin n ≃ strip)
    (offer : Offer) (w : Word (Bool × Bool) n) : Finset ι := by
  classical
  exact (Finset.univ.filter (wordMarked offer n w)).map
    (order.toEmbedding.trans (Function.Embedding.subtype (· ∈ strip)))

omit [DecidableEq ι] in
theorem mem_wordMarkedSites_iff (strip : Finset ι) {n : ℕ} (order : Fin n ≃ strip)
    (offer : Offer) (w : Word (Bool × Bool) n) {i : ι} :
    i ∈ wordMarkedSites strip order offer w ↔
      ∃ hi : i ∈ strip, wordMarked offer n w (order.symm ⟨i, hi⟩) := by
  classical
  unfold wordMarkedSites
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hi
    change (order j).val = i at he
    subst i
    refine ⟨(order j).property, ?_⟩
    change wordMarked offer n w (order.symm (order j))
    rw [Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hj).2
  · rintro ⟨hi, hm⟩
    refine Finset.mem_map.mpr ⟨order.symm ⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, ?_⟩
    simp

/-- The actual real activation when the given strip output is filled
with fixed old values and the constant tail value. -/
noncomputable def wordActivation (old strip : Finset ι) (sample : ι → Bool)
    {n : ℕ} (order : Fin n ≃ strip) (word : Word Bool n) (tail : Bool) : ι → ℝ :=
  fun i => if i ∈ old then bitActivation (sample i)
    else if hi : i ∈ strip then bitActivation (wordEquivFin Bool n word (order.symm ⟨i, hi⟩))
    else bitActivation tail

theorem wordActivation_mem_Icc (old strip : Finset ι) (sample : ι → Bool)
    {n : ℕ} (order : Fin n ≃ strip) (word : Word Bool n) (tail : Bool) (i : ι) :
    wordActivation old strip sample order word tail i ∈ Set.Icc (0 : ℝ) 1 := by
  have hb : ∀ b, bitActivation b ∈ Set.Icc (0 : ℝ) 1 := by intro b; cases b <;> simp [bitActivation]
  unfold wordActivation
  split <;> first | exact hb _ | split <;> exact hb _

theorem wordActivation_mark_zero (old strip : Finset ι) (hdisj : Disjoint old strip)
    (sample : ι → Bool) {n : ℕ} (order : Fin n ≃ strip)
    (offer : Offer) (raw : Word (Bool × Bool) n) {i : ι}
    (hi : i ∈ wordMarkedSites strip order offer raw) :
    wordActivation old strip sample order (forcedWord offer false n raw) true i = 0 := by
  classical
  obtain ⟨his, hm⟩ := (mem_wordMarkedSites_iff strip order offer raw).mp hi
  have hio : i ∉ old := fun h => Finset.disjoint_left.mp hdisj h his
  simp only [wordActivation, if_neg hio, dif_pos his, forcedWord_apply, if_pos hm, bitActivation, Bool.false_eq_true, if_false]

theorem wordActivation_tail_one [Fintype ι] (old strip : Finset ι) (sample : ι → Bool)
    {n : ℕ} (order : Fin n ≃ strip) (word : Word Bool n) {i : ι}
    (hi : i ∈ Finset.univ \ (old ∪ strip)) :
    wordActivation old strip sample order word true i = 1 := by
  have h := (Finset.mem_sdiff.mp hi).2
  have ho : i ∉ old := fun hi => h (Finset.mem_union_left _ hi)
  have hs : i ∉ strip := fun hi => h (Finset.mem_union_right _ hi)
  simp [wordActivation, bitActivation, ho, hs]

/-- The full original strip background with zero tail. -/
noncomputable def originalStripActivation (old strip : Finset ι) (sample : ι → Bool)
    {n : ℕ} (order : Fin n ≃ strip) (originals : Fin n → Bool) : ι → ℝ :=
  wordActivation old strip sample order ((wordEquivFin Bool n).symm originals) false

/-- The forced lower output with tail one agrees with the original
background at every previously revealed or unmarked strip site. -/
theorem forcedLower_agrees_original [Fintype ι] (old strip : Finset ι) (sample : ι → Bool)
    {n : ℕ} (order : Fin n ≃ strip) (offer : Offer) (raw : Word (Bool × Bool) n)
    {i : ι} (hi : i ∈ old ∪ strip) (hm : i ∉ wordMarkedSites strip order offer raw) :
    wordActivation old strip sample order (forcedWord offer false n raw) true i =
      originalStripActivation old strip sample order (fun j => (wordEquivFin (Bool × Bool) n raw j).1) i := by
  classical
  by_cases ho : i ∈ old
  · simp [wordActivation, originalStripActivation, ho]
  · have hs := (Finset.mem_union.mp hi).resolve_left ho
    have hm' : ¬ wordMarked offer n raw (order.symm ⟨i, hs⟩) :=
      fun h => hm ((mem_wordMarkedSites_iff strip order offer raw).mpr ⟨hs, h⟩)
    simp only [wordActivation, originalStripActivation, if_neg ho, dif_pos hs,
      forcedWord_apply, if_neg hm', Equiv.apply_symm_apply]

/-- Setting the marks from zero to one and the tail from one to zero
is exactly the endpoint of the signed activation path in Section 5.3. -/
theorem activationPath_forcedWords [Fintype ι] (old strip : Finset ι) (hdisj : Disjoint old strip)
    (sample : ι → Bool) {n : ℕ} (order : Fin n ≃ strip)
    (offer : Offer) (raw : Word (Bool × Bool) n) :
    activationPath (wordActivation old strip sample order (forcedWord offer false n raw) true)
        (wordMarkedSites strip order offer raw) (Finset.univ \ (old ∪ strip)) 1 =
      wordActivation old strip sample order (forcedWord offer true n raw) false := by
  classical
  funext i
  have hm : i ∈ wordMarkedSites strip order offer raw →
      i ∈ strip := fun hi => ((mem_wordMarkedSites_iff strip order offer raw).mp hi).choose
  by_cases ho : i ∈ old
  · have hs : i ∉ strip := Finset.disjoint_left.mp hdisj ho
    have hmark : i ∉ wordMarkedSites strip order offer raw := fun h => hs (hm h)
    have ht : i ∉ Finset.univ \ (old ∪ strip) := by simp [ho]
    rw [activationPath_outside 1 hmark ht]
    simp [wordActivation, ho]
  · by_cases hs : i ∈ strip
    · have ht : i ∉ Finset.univ \ (old ∪ strip) := by simp [hs]
      by_cases hm' : wordMarked offer n raw (order.symm ⟨i, hs⟩)
      · have hmark := (mem_wordMarkedSites_iff strip order offer raw).mpr ⟨hs, hm'⟩
        simp [activationPath, signedActivation, wordActivation, ho, hs, hmark, ht,
          forcedWord_apply, hm', bitActivation]
      · have hmark : i ∉ wordMarkedSites strip order offer raw := fun he =>
          hm' ((mem_wordMarkedSites_iff strip order offer raw).mp he).choose_spec
        rw [activationPath_outside 1 hmark ht]
        simp [wordActivation, ho, hs, forcedWord_apply, hm']
    · have hmark : i ∉ wordMarkedSites strip order offer raw := fun he => hs (hm he)
      have ht : i ∈ Finset.univ \ (old ∪ strip) := by simp [ho, hs]
      simp [activationPath, signedActivation, wordActivation, ho, hs, hmark, ht, bitActivation]

end QuantumPercolation
