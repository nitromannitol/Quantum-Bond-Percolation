import QuantumPercolation.Probability.ConditionalForcedSites

/-! On any continued run, the earlier selected sites remain in the
current mark set. -/

namespace QuantumPercolation.FiniteLaw.MarkLayers

variable {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [Module ℝ G]
  (rule : MarkLayers ι G)

theorem marksAfter_prefix_of_some :
    ∀ n (w : Word (ι → Bool) n) (marks : Finset ι),
      rule.marksAfter n w = some marks →
      ∀ j (hj : j ≤ n), ∃ earlier, rule.marksAfter j (wordPrefix j n hj w) = some earlier ∧
        earlier ⊆ marks := by
  intro n
  induction n with
  | zero =>
    intro w marks hw j hj
    have he : j = 0 := by omega
    subst j
    exact ⟨marks, by simpa only [wordPrefix_self] using hw, Finset.Subset.rfl⟩
  | succ n ih =>
    intro w marks hw j hj
    by_cases h : j = n + 1
    · subst j
      exact ⟨marks, by simpa only [wordPrefix_self] using hw, Finset.Subset.rfl⟩
    have hj' : j ≤ n := by omega
    rw [marksAfter] at hw
    cases hp : rule.marksAfter n w.1 with
    | none => simp [hp] at hw
    | some prev =>
      simp only [hp] at hw
      cases hc : chooseLayerField (rule.field n prev) (rule.untreated n) prev rule.δ_pos with
      | none => simp [hc] at hw
      | some gx =>
        obtain ⟨g, x⟩ := gx
        simp only [hc, Option.some.injEq] at hw
        obtain ⟨earlier, he, hsub⟩ := ih w.1 prev hp j hj'
        refine ⟨earlier, ?_, hsub.trans ?_⟩
        · rwa [wordPrefix_succ hj']
        · rw [← hw]
          exact Finset.subset_union_left

theorem mem_marksAfter_succ_of_coin {j : ℕ} {past : Word (ι → Bool) j}
    {coins : ι → Bool} {g : G} {x i : ι}
    (hc : rule.choiceAt j past = some (g, x)) (hi : i ∈ rule.offerSites j x)
    (hcoin : coins i = true) :
    ∃ marks, rule.marksAfter (j + 1) (past, coins) = some marks ∧ i ∈ marks := by
  obtain ⟨prev, hprev, _⟩ := rule.choiceAt_spec hc
  have hchoose : chooseLayerField (rule.field j prev) (rule.untreated j) prev rule.δ_pos =
      some (g, x) := by simpa only [choiceAt, hprev] using hc
  refine ⟨prev ∪ (rule.offerSites j x).filter (fun i => coins i = true), ?_,
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hcoin⟩)⟩
  simp only [marksAfter, hprev, hchoose]

theorem wordPrefix_trans {α : Type*} {j k n : ℕ} (hj : j ≤ k) (hk : k ≤ n)
    (w : Word α n) :
    wordPrefix j k hj (wordPrefix k n hk w) = wordPrefix j n (hj.trans hk) w := by
  unfold wordPrefix
  congr 1
  funext i
  rw [Equiv.apply_symm_apply]
  rfl

theorem wordPrefix_succ_decompose {α : Type*} (j n : ℕ) (hj : j < n) (w : Word α n) :
    wordPrefix (j + 1) n hj w =
      (wordPrefix j n hj.le w, wordEquivFin α n w ⟨j, hj⟩) := by
  apply (wordEquivFin α (j + 1)).injective
  funext i
  have hp (i : Fin (j + 1)) :
      wordEquivFin α (j + 1) (wordPrefix (j + 1) n hj w) i =
        wordEquivFin α n w (Fin.castLE hj i) := by
    unfold wordPrefix
    rw [Equiv.apply_symm_apply]
  have hq (i : Fin j) :
      wordEquivFin α j (wordPrefix j n hj.le w) i =
        wordEquivFin α n w (Fin.castLE hj.le i) := by
    unfold wordPrefix
    rw [Equiv.apply_symm_apply]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [hp, wordEquivFin_apply_last]
    rfl
  · rw [hp, wordEquivFin_apply_castSucc, hq]
    rfl

/-- A site selected in an earlier layer belongs to the mark set at
every later continued layer. -/
theorem selected_mem_later_marks {n : ℕ} (w : Word (ι → Bool) n)
    {j k : ℕ} (hjk : j < k) (hkn : k ≤ n)
    {g : G} {x i : ι} {marks : Finset ι}
    (hc : rule.choiceAt j (wordPrefix j n (hjk.le.trans hkn) w) = some (g, x))
    (hi : i ∈ rule.offerSites j x)
    (hcoin : wordEquivFin (ι → Bool) n w ⟨j, hjk.trans_le hkn⟩ i = true)
    (hmarks : rule.marksAfter k (wordPrefix k n hkn w) = some marks) :
    i ∈ marks := by
  obtain ⟨earlier, he, hsub⟩ := rule.marksAfter_prefix_of_some k
    (wordPrefix k n hkn w) marks hmarks (j + 1) hjk
  rw [wordPrefix_trans hjk hkn, wordPrefix_succ_decompose j n (hjk.trans_le hkn)] at he
  obtain ⟨selected, hs, hmem⟩ := rule.mem_marksAfter_succ_of_coin hc hi hcoin
  rw [hs] at he
  exact hsub (Option.some.inj he ▸ hmem)

theorem marksAfter_subset {E : Finset ι} (hU : ∀ j, rule.untreated j ⊆ E) :
    ∀ n (w : Word (ι → Bool) n) (marks : Finset ι),
      rule.marksAfter n w = some marks → marks ⊆ E := by
  intro n
  induction n with
  | zero =>
    intro w marks hw
    have he : ∅ = marks := Option.some.inj hw
    rw [← he]
    exact Finset.empty_subset _
  | succ n ih =>
    intro w marks hw
    rw [marksAfter] at hw
    cases hp : rule.marksAfter n w.1 with
    | none => simp [hp] at hw
    | some prev =>
      simp only [hp] at hw
      cases hc : chooseLayerField (rule.field n prev) (rule.untreated n) prev rule.δ_pos with
      | none => simp [hc] at hw
      | some gx =>
        obtain ⟨g, x⟩ := gx
        simp only [hc, Option.some.injEq] at hw
        rw [← hw]
        exact Finset.union_subset (ih w.1 prev hp)
          ((Finset.filter_subset _ _).trans (Finset.inter_subset_left.trans (hU n)))

end QuantumPercolation.FiniteLaw.MarkLayers

namespace QuantumPercolation.FiniteLaw.MarkLayers

open Matrix
variable {ι G : Type} [DecidableEq ι] [Fintype G] (rule : MarkLayers ι (G → ℝ))

theorem successfulLayerData_spec (T : Matrix ι G ℝ) (threshold : ℝ)
    (n : ℕ) (w : Word (ι → Bool) n)
    (j : successTimes (rule.layerSuccess T.mulVecLin threshold) n w) :
    ∃ hj : j.val < n, ∃ x,
      rule.choiceAt j.val (wordPrefix j.val n hj.le w) =
        some ((rule.successfulLayerData T threshold n w j).1, x) ∧
      (rule.successfulLayerData T threshold n w j).2 ∈ rule.offerSites j.val x ∧
      wordEquivFin (ι → Bool) n w ⟨j.val, hj⟩
        (rule.successfulLayerData T threshold n w j).2 = true := by
  unfold successfulLayerData
  let hw := successTimes_mem_witness (rule.layerSuccess T.mulVecLin threshold) n w j.property
  let h := hw.choose_spec
  exact ⟨hw.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.choose_spec.1, h.choose_spec.choose_spec.2.choose_spec.2.1⟩

end QuantumPercolation.FiniteLaw.MarkLayers
