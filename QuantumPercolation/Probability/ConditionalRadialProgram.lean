import QuantumPercolation.Probability.ConditionalStripProgram
import QuantumPercolation.Probability.ConditionalRadialSchedule
import QuantumPercolation.Probability.CountingRadial

/-! Instantiate the predictable strip program with the deterministic
radius ordering, layer starts and disjoint offered radial ranges. -/

namespace QuantumPercolation

open FiniteLaw
variable {ι G : Type} [DecidableEq ι] [Fintype ι] [AddCommMonoid G] [Module ℝ G]
  {n L h b width : ℕ}

omit [Fintype ι] in
theorem exists_radial_strip_program (E : Finset ι) (r : ι → ℕ)
    (order : Fin n ≃ radialStrip E r b width)
    (hr : Monotone (fun i => r (order i).val))
    (hL : 0 < L) (hh : 0 < h) (hwidth : 10*h*L ≤ width)
    (rule : (Fin n → Bool) → MarkLayers ι G)
    (hU : ∀ a a', (rule a).untreated = (rule a').untreated)
    (hW : ∀ a a', (rule a).neighborhood = (rule a').neighborhood)
    (hδ : ∀ a a', (rule a).δ = (rule a').δ)
    (hfield : ∀ j a a', (∀ i : Fin n, r (order i).val < layerStart b h j → a i = a' i) →
      ∀ marks, (rule a).field j marks = (rule a').field j marks)
    (hoff : ∀ originals j marks g x,
      chooseLayerField ((rule originals).field j marks) ((rule originals).untreated j) marks
        (rule originals).δ_pos = some (g, x) →
      ∀ i ∈ (rule originals).offerSites j x, i ∈ E ∧
        layerStart b h j ≤ r i ∧ r i < layerStart b h j + 4*h)
    (B : ℕ) (hcap : ∀ originals j x, ((rule originals).offerSites j x).card ≤ B) :
    ∃ layer : ℕ → Fin L, ∃ offer : Offer,
      (∀ w : Word (Bool × Bool) n, offerCount offer n w ≤ L * B) ∧
      (∀ originals, ∀ j < L, ∀ marks g x,
        chooseLayerField ((rule originals).field j marks) ((rule originals).untreated j) marks
          (rule originals).δ_pos = some (g, x) →
        ∀ i ∈ (rule originals).offerSites j x, ∃ hi : i ∈ radialStrip E r b width,
          (layer (order.symm ⟨i, hi⟩).val).val = j ∧
          (radialLayerNumber L b h hL (r i)).val = j) ∧
      (∀ (w : Word (Bool × Bool) n) (i : Fin n),
        let samples := wordEquivFin (Bool × Bool) n w
        let R := rule (fun j => (samples j).1)
        let coins := stripCoins _ order (fun j => (samples j).2)
        offer i.val (wordPrefix i.val n i.isLt.le w) = true ↔
          ∃ g x, R.choiceAt (layer i.val).val (MarkLayers.repeatSiteCoins (layer i.val).val coins) =
            some (g, x) ∧ (order i).val ∈ R.offerSites (layer i.val).val x) := by
  let strip := radialStrip E r b width
  let radius := fun i : Fin n => r (order i).val
  let layer := radialWordLayer radius b h hL
  let start := fun j : Fin L => radialPrefixLength radius (layerStart b h j.val)
  have hb (i : Fin n) : b ≤ radius i := (mem_radialStrip.mp (order i).property).2.1
  have hstart : ∀ i, start (layer i) ≤ i := radialWordLayer_start radius hr b h hL hb
  let offer := stripWordOffer strip order rule layer start hstart
  have hcard : ∀ w : Word (Bool × Bool) n, offerCount offer n w ≤ L * B :=
    offerCount_stripWordOffer_le strip order rule layer start hstart B hcap
  have hsites (originals : Fin n → Bool) (j : ℕ) (hj : j < L) (marks : Finset ι)
      (g : G) (x : ι)
      (hc : chooseLayerField ((rule originals).field j marks) ((rule originals).untreated j)
        marks (rule originals).δ_pos = some (g, x))
      (i : ι) (hi : i ∈ (rule originals).offerSites j x) : i ∈ strip ∧
          layerStart b h j ≤ r i ∧ r i < layerStart b h j + 4*h := by
    obtain ⟨he, hlo, hhi⟩ := hoff originals j marks g x hc i hi
    have hsep := Nat.mul_le_mul_left (10*h) (Nat.succ_le_iff.mpr hj)
    rw [Nat.mul_succ] at hsep
    have hs : i ∈ strip := mem_radialStrip.mpr ⟨he, by
      unfold layerStart at hlo
      omega, by unfold layerStart at hhi; omega⟩
    exact ⟨hs, hlo, hhi⟩
  refine ⟨layer, offer, hcard, ?_, ?_⟩
  · intro originals j hj marks g x hc i hi
    obtain ⟨hs, hlo, hhi⟩ := hsites originals j hj marks g x hc i hi
    have hnum := radialLayerNumber_eq hL hh hj hlo (by omega : r i < layerStart b h j + 10*h)
    refine ⟨hs, ?_, hnum⟩
    let k := order.symm ⟨i, hs⟩
    have he : (order k).val = i := congrArg Subtype.val (order.apply_symm_apply ⟨i, hs⟩)
    change (layer k.val).val = j
    simp only [layer, radialWordLayer, dif_pos k.isLt]
    change (radialLayerNumber L b h hL (r (order k).val)).val = j
    rw [he, hnum]
  · intro w i
    apply stripWordOffer_eq_choice strip order rule layer start hstart hU hW hδ
    · intro j a a' hagree k hk marks
      apply hfield k a a' _ marks
      intro x hx
      have hle : layerStart b h k ≤ layerStart b h j.val :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (10*h) hk) b
      exact hagree x ((lt_radialPrefixLength_iff radius hr _ x).mpr (hx.trans_le hle))
    · intro j a k hk marks g x hc y hy
      obtain ⟨hs, hlo, hhi⟩ := hsites a k (hk.trans j.isLt) marks g x hc y hy
      have hsep := layer_separation (b := b) (h := h) hk
      refine ⟨hs, (lt_radialPrefixLength_iff radius hr _ _).mpr ?_⟩
      change r (order (order.symm ⟨y, hs⟩)).val < layerStart b h j.val
      rw [Equiv.apply_symm_apply]
      change r y < layerStart b h j.val
      omega

end QuantumPercolation
