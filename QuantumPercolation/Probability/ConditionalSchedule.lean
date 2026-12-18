import QuantumPercolation.Probability.ConditionalWordOrder
import QuantumPercolation.Probability.ConditionalStopping

/-! Connect whole-layer selection to the predictable one-coordinate offer law. -/

namespace QuantumPercolation.FiniteLaw

/-- Keep exactly the earlier samples of a word, in the same order. -/
def wordPrefix {γ : Type*} (m n : ℕ) (hm : m ≤ n) (w : Word γ n) : Word γ m :=
  (wordEquivFin γ m).symm (fun i => wordEquivFin γ n w (Fin.castLE hm i))

theorem wordPrefix_succ {γ : Type*} {m n : ℕ} (hm : m ≤ n) (w : Word γ (n + 1)) :
    wordPrefix m (n + 1) (Nat.le_succ_of_le hm) w = wordPrefix m n hm w.1 := by
  unfold wordPrefix
  apply congrArg (wordEquivFin γ m).symm
  funext i
  have hcast : Fin.castLE (Nat.le_succ_of_le hm) i = (Fin.castLE hm i).castSucc := Fin.ext rfl
  rw [hcast]
  change @Fin.snoc n (fun _ => γ) (wordEquivFin γ n w.1) w.2 (Fin.castLE hm i).castSucc = _
  exact Fin.snoc_castSucc _ _ _

/-- A layer choice sees only samples strictly before the layer starts.
This includes both the original bits and the fresh mark coins from those
earlier layers. -/
noncomputable def layerOffer {layers : ℕ} (layer : ℕ → Fin layers) (start : Fin layers → ℕ)
    (hstart : ∀ i, start (layer i) ≤ i)
    (choose : ∀ j, Word (Bool × Bool) (start j) → Finset ℕ) : Offer :=
  fun i w => decide (i ∈ choose (layer i) (wordPrefix (start (layer i)) i (hstart i) w))

private noncomputable def offeredSites (offer : Offer) : ∀ n, Word (Bool × Bool) n → Finset ℕ
  | 0, _ => ∅
  | n + 1, w => if offer n w.1 then insert n (offeredSites offer n w.1) else offeredSites offer n w.1

private theorem offeredSites_subset_range (offer : Offer) (n : ℕ) (w : Word (Bool × Bool) n) :
    offeredSites offer n w ⊆ Finset.range n := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    have hs := (ih w.1).trans (Finset.range_mono (Nat.le_succ n))
    rw [offeredSites]
    split
    · exact Finset.insert_subset (Finset.mem_range.mpr (Nat.lt_succ_self n)) hs
    · exact hs

private theorem card_offeredSites (offer : Offer) (n : ℕ) (w : Word (Bool × Bool) n) :
    (offeredSites offer n w).card = offerCount offer n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n ∉ offeredSites offer n w.1 := fun h =>
      (Nat.lt_irrefl n) (Finset.mem_range.mp (offeredSites_subset_range offer n w.1 h))
    rw [offeredSites, offerCount]
    split <;> simp [*, Finset.card_insert_of_notMem hn]

/-- A whole-layer selection with at most B offered sites in each of L
layers gives a pathwise bound of LB on the number of offered sites. -/
theorem offerCount_layerOffer_le {L : ℕ} (layer : ℕ → Fin L) (start : Fin L → ℕ)
    (hstart : ∀ i, start (layer i) ≤ i)
    (choose : ∀ j, Word (Bool × Bool) (start j) → Finset ℕ)
    (B : ℕ) (hcap : ∀ j v, (choose j v).card ≤ B) (n : ℕ) (w : Word (Bool × Bool) n) :
    offerCount (layerOffer layer start hstart choose) n w ≤ L * B := by
  let offer := layerOffer layer start hstart choose
  let selected (n : ℕ) (w : Word (Bool × Bool) n) (j : Fin L) : Finset ℕ :=
    if h : start j ≤ n then choose j (wordPrefix (start j) n h w) else ∅
  have hbound (j : Fin L) : (selected n w j).card ≤ B := by
    unfold selected
    split
    · exact hcap _ _
    · exact Nat.zero_le _
  have hincl : offeredSites offer n w ⊆ Finset.univ.biUnion (selected n w) := by
    clear hbound
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih =>
      have hstep (j : Fin L) : selected n w.1 j ⊆ selected (n + 1) w j := by
        by_cases hj : start j ≤ n
        · simp only [selected, dif_pos hj, dif_pos (Nat.le_succ_of_le hj), wordPrefix_succ hj]
          exact Finset.Subset.rfl
        · simp only [selected, dif_neg hj]
          exact Finset.empty_subset _
      have hold : offeredSites offer n w.1 ⊆ Finset.univ.biUnion (selected (n + 1) w) := by
        intro i hi
        obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp (ih w.1 hi)
        exact Finset.mem_biUnion.mpr ⟨j, hj, hstep j hm⟩
      rw [offeredSites]
      split
      · rename_i h
        apply Finset.insert_subset _ hold
        apply Finset.mem_biUnion.mpr
        refine ⟨layer n, Finset.mem_univ _, ?_⟩
        simp only [selected, dif_pos (Nat.le_succ_of_le (hstart n)), wordPrefix_succ (hstart n)]
        exact of_decide_eq_true h
      · exact hold
  change offerCount offer n w ≤ L * B
  rw [← card_offeredSites]
  calc
    _ ≤ (Finset.univ.biUnion (selected n w)).card := Finset.card_le_card hincl
    _ ≤ ∑ j, (selected n w j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin L, B := Finset.sum_le_sum fun j _ => hbound j
    _ = _ := by simp

/-- The manuscript's L=ρ⁴³ layers and B=ρ maximum offers per layer
give the Section 5.4 cap ρ⁴⁴ on the word of all original strip bits. -/
theorem offerCount_layerOffer_strip (ρ : ℕ) (layer : ℕ → Fin (ρ ^ 43))
    (start : Fin (ρ ^ 43) → ℕ) (hstart : ∀ i, start (layer i) ≤ i)
    (choose : ∀ j, Word (Bool × Bool) (start j) → Finset ℕ)
    (hcap : ∀ j v, (choose j v).card ≤ ρ) (n : ℕ) (w : Word (Bool × Bool) n) :
    offerCount (layerOffer layer start hstart choose) n w ≤ ρ ^ 44 := by
  exact offerCount_layerOffer_le layer start hstart choose ρ hcap n w

end QuantumPercolation.FiniteLaw
