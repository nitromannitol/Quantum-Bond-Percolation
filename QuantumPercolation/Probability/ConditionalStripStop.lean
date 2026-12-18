import QuantumPercolation.Probability.ConditionalStripProgram

/-! Identify the mark set of a stopped whole-layer run with the
marked coordinates of the predictable forced word. -/

namespace QuantumPercolation.FiniteLaw.MarkLayers

variable {ι G : Type*} [DecidableEq ι] [AddCommMonoid G] [Module ℝ G]
  (R : MarkLayers ι G) (coins : ι → Bool)

theorem exists_stop_of_marksAfter_none :
    ∀ n, R.marksAfter n (repeatSiteCoins n coins) = none →
      ∃ j < n, ∃ marks, R.marksAfter j (repeatSiteCoins j coins) = some marks ∧
        R.choiceAt j (repeatSiteCoins j coins) = none := by
  intro n
  induction n with
  | zero => simp [marksAfter]
  | succ n ih =>
    intro hn
    cases hp : R.marksAfter n (repeatSiteCoins n coins) with
    | none =>
      obtain ⟨j, hj, marks, hm, hc⟩ := ih hp
      exact ⟨j, by omega, marks, hm, hc⟩
    | some marks =>
      refine ⟨n, by omega, marks, hp, ?_⟩
      rw [repeatSiteCoins_succ, marksAfter] at hn
      unfold choiceAt
      rw [hp]
      cases hc : chooseLayerField (R.field n marks) (R.untreated n) marks R.δ_pos with
      | none => simp only [hc]
      | some gx => simp [hp, hc] at hn

theorem choiceAt_none_of_stopped {j : ℕ}
    (hstop : R.choiceAt j (repeatSiteCoins j coins) = none) :
    ∀ k, j ≤ k → R.choiceAt k (repeatSiteCoins k coins) = none := by
  have hnone : R.marksAfter (j + 1) (repeatSiteCoins (j + 1) coins) = none := by
    by_contra! hn
    rw [repeatSiteCoins_succ, marksAfter_succ_ne_none_iff] at hn
    obtain ⟨g, hg⟩ := hn
    rw [hstop] at hg
    contradiction
  have hmore : ∀ k, j + 1 ≤ k → R.marksAfter k (repeatSiteCoins k coins) = none := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hnone
    | succ k hk ih => rw [repeatSiteCoins_succ, marksAfter, ih]
  intro k hk
  by_cases he : k = j
  · subst k
    exact hstop
  unfold choiceAt
  rw [hmore k (by omega)]

theorem mem_marksAfter_iff :
    ∀ n marks, R.marksAfter n (repeatSiteCoins n coins) = some marks →
      ∀ i, i ∈ marks ↔ ∃ k < n, ∃ g x,
        R.choiceAt k (repeatSiteCoins k coins) = some (g, x) ∧
        i ∈ R.offerSites k x ∧ coins i = true := by
  intro n
  induction n with
  | zero =>
    intro marks hm i
    have he : ∅ = marks := Option.some.inj hm
    rw [← he]
    simp
  | succ n ih =>
    intro marks hm i
    rw [repeatSiteCoins_succ, marksAfter] at hm
    cases hp : R.marksAfter n (repeatSiteCoins n coins) with
    | none => simp [hp] at hm
    | some prev =>
      simp only [hp] at hm
      cases hc : chooseLayerField (R.field n prev) (R.untreated n) prev R.δ_pos with
      | none => simp [hc] at hm
      | some gx =>
        obtain ⟨g, x⟩ := gx
        simp only [hc, Option.some.injEq] at hm
        rw [← hm, Finset.mem_union, Finset.mem_filter, ih prev hp i]
        have hchoice : R.choiceAt n (repeatSiteCoins n coins) = some (g, x) := by
          simp only [choiceAt, hp, hc]
        constructor
        · rintro (⟨k, hk, g', x', h⟩ | ⟨hi, hcoin⟩)
          · exact ⟨k, by omega, g', x', h⟩
          · exact ⟨n, by omega, g, x, hchoice, hi, hcoin⟩
        · rintro ⟨k, hk, g', x', hc', hi, hcoin⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inl ⟨k, hlt, g', x', hc', hi, hcoin⟩
          · rw [hchoice] at hc'
            obtain ⟨hg, hx⟩ := Prod.mk.inj (Option.some.inj hc')
            exact Or.inr ⟨hx ▸ hi, hcoin⟩

end QuantumPercolation.FiniteLaw.MarkLayers

namespace QuantumPercolation.FiniteLaw

variable {ι G : Type} [DecidableEq ι] [Fintype ι] [AddCommMonoid G] [Module ℝ G]
  {n L : ℕ}

omit [Fintype ι] in
/-- On a successfully stopped run, the exact marks in the forced word
are exactly those accumulated before the stop. -/
theorem wordMarkedSites_eq_at_strip_stop (strip : Finset ι) (order : Fin n ≃ strip)
    (R : MarkLayers ι G) (layer : ℕ → Fin L)
    (offer : Offer) (w : Word (Bool × Bool) n) (j : ℕ) (hj : j < L)
    (marks : Finset ι)
    (hchoice : ∀ i : Fin n,
      offer i.val (wordPrefix i.val n i.isLt.le w) = true ↔
        ∃ g x, R.choiceAt (layer i.val).val
          (MarkLayers.repeatSiteCoins (layer i.val).val
            (stripCoins strip order (fun i => (wordEquivFin (Bool × Bool) n w i).2))) =
          some (g, x) ∧ (order i).val ∈ R.offerSites (layer i.val).val x)
    (heligible : ∀ k < L, ∀ g x,
      R.choiceAt k (MarkLayers.repeatSiteCoins k
        (stripCoins strip order (fun i => (wordEquivFin (Bool × Bool) n w i).2))) = some (g, x) →
      ∀ i ∈ R.offerSites k x, ∃ hi : i ∈ strip, (layer (order.symm ⟨i, hi⟩).val).val = k)
    (hm : R.marksAfter j (MarkLayers.repeatSiteCoins j
      (stripCoins strip order (fun i => (wordEquivFin (Bool × Bool) n w i).2))) = some marks)
    (hstop : R.choiceAt j (MarkLayers.repeatSiteCoins j
      (stripCoins strip order (fun i => (wordEquivFin (Bool × Bool) n w i).2))) = none) :
    wordMarkedSites strip order offer w = marks := by
  let coins := stripCoins strip order (fun i => (wordEquivFin (Bool × Bool) n w i).2)
  have hnone := R.choiceAt_none_of_stopped coins hstop
  ext i
  rw [mem_wordMarkedSites_iff, R.mem_marksAfter_iff coins j marks hm i]
  constructor
  · rintro ⟨his, hmark⟩
    let k := order.symm ⟨i, his⟩
    obtain ⟨hoff, hcoin⟩ := hmark
    obtain ⟨g, x, hc, hi⟩ := (hchoice k).mp hoff
    have hlt : (layer k.val).val < j := by
      by_contra! hle
      rw [hnone _ hle] at hc
      contradiction
    have he : (order k).val = i := congrArg Subtype.val (order.apply_symm_apply ⟨i, his⟩)
    refine ⟨(layer k.val).val, hlt, g, x, hc, he ▸ hi, ?_⟩
    change stripCoins strip order (fun i => (wordEquivFin (Bool × Bool) n w i).2) i = true
    rw [← he, stripCoins_apply]
    exact hcoin
  · rintro ⟨k, hk, g, x, hc, hi, hcoin⟩
    obtain ⟨his, hkl⟩ := heligible k (hk.trans hj) g x hc i hi
    let p := order.symm ⟨i, his⟩
    refine ⟨his, ?_⟩
    have he : (order p).val = i := congrArg Subtype.val (order.apply_symm_apply ⟨i, his⟩)
    have hkl' : (layer p.val).val = k := hkl
    have hchoice' := (hchoice p).mpr ⟨g, x, by rw [hkl']; exact hc,
      by rw [hkl', he]; exact hi⟩
    refine ⟨hchoice', ?_⟩
    change stripCoins strip order (fun i => (wordEquivFin (Bool × Bool) n w i).2) i = true at hcoin
    rwa [← he, stripCoins_apply] at hcoin

end QuantumPercolation.FiniteLaw
