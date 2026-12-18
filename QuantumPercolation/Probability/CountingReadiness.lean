import QuantumPercolation.Probability.ConditionalTrials

/-! Greedy separation and the finite union bound for nonreadiness in §4.4. -/

namespace QuantumPercolation.FiniteLaw

open Finset

/-- If a selected site rules out at most B candidates, greedy selection
produces k separated sites from a set of at least Bk candidates. -/
theorem exists_separated_subset {α : Type*} (near : α → α → Prop)
    [DecidableRel near] (hrefl : ∀ x, near x x) (hsymm : ∀ ⦃x y⦄, near x y → near y x) {B : ℕ}
    (hB : 0 < B) (k : ℕ) (s : Finset α)
    (hball : ∀ x ∈ s, (s.filter (near x)).card ≤ B) (hsize : B * k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ (↑t : Set α).Pairwise (fun x y => ¬ near x y) := by
  classical
  induction k generalizing s with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    have hs : s.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.mul_pos hB (Nat.succ_pos _)) hsize)
    obtain ⟨x, hx⟩ := hs
    let rem := s.filter (fun y => ¬ near x y)
    have hrem : rem ⊆ s := filter_subset _ _
    have hsplit : (s.filter (near x)).card + rem.card = s.card :=
      card_filter_add_card_filter_not (near x)
    have hrsize : B * k ≤ rem.card := by
      rw [Nat.mul_succ] at hsize
      have hb := hball x hx
      omega
    obtain ⟨t, hts, hcard, hsep⟩ := ih rem (fun y hy =>
      (card_le_card (filter_subset_filter _ hrem)).trans (hball y (hrem hy))) hrsize
    have hxt : x ∉ t := fun h => (mem_filter.mp (hts h)).2 (hrefl x)
    refine ⟨insert x t, insert_subset hx (hts.trans hrem), ?_, ?_⟩
    · rw [card_insert_of_notMem hxt, hcard]
    · intro a ha b hb hab
      simp only [mem_coe, mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact (mem_filter.mp (hts hb)).2
      · exact fun h => (mem_filter.mp (hts ha)).2 (hsymm h)
      · exact hsep ha hb hab

/-- For each fixed separated k-set, bound the joint exceptional-site event
before taking the union. The selection of the separated set can then
depend on all of the samples. -/
theorem prob_many_sites_le {α Ω : Type*} [Fintype Ω] [DecidableEq α]
    (P : FiniteLaw Ω) (near : α → α → Prop) [DecidableRel near]
    (hrefl : ∀ x, near x x) (hsymm : ∀ ⦃x y⦄, near x y → near y x)
    (candidate : Finset α) (exceptional : Ω → Finset α)
    {B k : ℕ} (hB : 0 < B) {r : ℝ} (hr : 0 ≤ r)
    (hsub : ∀ w, exceptional w ⊆ candidate)
    (hball : ∀ x ∈ candidate, (candidate.filter (near x)).card ≤ B)
    (hindep : ∀ t ⊆ candidate, t.card = k →
      (↑t : Set α).Pairwise (fun x y => ¬ near x y) →
      P.prob (fun w => t ⊆ exceptional w) ≤ r ^ k) :
    P.prob (fun w => B * k ≤ (exceptional w).card) ≤ ((candidate.card : ℝ) * r) ^ k := by
  classical
  let lists := (candidate.powersetCard k).filter
    (fun t : Finset α => (↑t : Set α).Pairwise (fun x y => ¬ near x y))
  calc
    _ ≤ P.prob (fun w => ∃ t ∈ lists, t ⊆ exceptional w) := by
      apply P.prob_mono
      intro w hw
      obtain ⟨t, hts, hc, hsep⟩ :=
        exists_separated_subset near hrefl hsymm hB k (exceptional w)
          (fun x hx => (card_le_card (filter_subset_filter _ (hsub w))).trans
            (hball x (hsub w hx))) hw
      exact ⟨t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hts.trans (hsub w), hc⟩, hsep⟩, hts⟩
    _ ≤ ∑ t ∈ lists, P.prob (fun w => t ⊆ exceptional w) := P.prob_exists_le_sum _ _
    _ ≤ ∑ _ ∈ lists, r ^ k := by
      apply sum_le_sum
      intro t ht
      have ⟨hc, hsep⟩ := mem_filter.mp ht
      exact hindep t (mem_powersetCard.mp hc).1 (mem_powersetCard.mp hc).2 hsep
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
      exact_mod_cast (card_filter_le _ _).trans
        (by rw [card_powersetCard]; exact Nat.choose_le_pow _ _)

end QuantumPercolation.FiniteLaw
