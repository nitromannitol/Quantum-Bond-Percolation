import QuantumPercolation.Probability.CountingRadialOrder
import QuantumPercolation.LayerGeometry

/-! Predictable layer indices for an actual radius-ordered strip. -/

namespace QuantumPercolation

theorem radial_rounds_pos (ρ : ℕ) (hρ : 2 ≤ ρ) : 0 < ρ^43 :=
  pow_pos ((show 0 < 2 by decide).trans_le hρ) 43

noncomputable def radialLayerNumber (L b h : ℕ) (hL : 0 < L) (r : ℕ) : Fin L :=
  ⟨min ((r - b) / (10 * h)) (L - 1), (min_le_right _ _).trans_lt (by omega)⟩

theorem radialLayerNumber_start_le {L b h r : ℕ} (hL : 0 < L) (hb : b ≤ r) :
    layerStart b h (radialLayerNumber L b h hL r).val ≤ r := by
  have hmul := Nat.mul_le_mul_left (10 * h)
    (min_le_left ((r - b) / (10 * h)) (L - 1))
  have hd := Nat.div_mul_le_self (r - b) (10 * h)
  rw [Nat.mul_comm] at hd
  change b + 10*h*min ((r-b)/(10*h)) (L-1) ≤ r
  omega

theorem radialLayerNumber_eq {L b h r j : ℕ} (hL : 0 < L) (hh : 0 < h) (hj : j < L)
    (hlo : layerStart b h j ≤ r) (hhi : r < layerStart b h j + 10*h) :
    (radialLayerNumber L b h hL r).val = j := by
  have hpos : 0 < 10 * h := by omega
  have he₁ : j ≤ (r - b) / (10*h) := (Nat.le_div_iff_mul_le hpos).mpr (by
    unfold layerStart at hlo
    rw [Nat.mul_comm]
    omega)
  have he₂ : (r - b) / (10*h) < j + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by
    unfold layerStart at hlo hhi
    rw [Nat.succ_mul, Nat.mul_comm j]
    omega)
  have he : (r - b) / (10*h) = j := by omega
  change min ((r - b) / (10*h)) (L - 1) = j
  rw [he, min_eq_left (by omega)]

/-- Extend the layer number from the finite radius-ordered sample
to natural indices. Indices outside the word do not affect the run. -/
noncomputable def radialWordLayer {n L : ℕ} (radius : Fin n → ℕ) (b h : ℕ) (hL : 0 < L)
    (i : ℕ) : Fin L :=
  if hi : i < n then radialLayerNumber L b h hL (radius ⟨i, hi⟩)
  else ⟨L - 1, by omega⟩

theorem radialWordLayer_start {n L : ℕ} (radius : Fin n → ℕ) (hr : Monotone radius)
    (b h : ℕ) (hL : 0 < L) (hb : ∀ i, b ≤ radius i) :
    ∀ i, radialPrefixLength radius (layerStart b h (radialWordLayer radius b h hL i).val) ≤ i := by
  intro i
  by_cases hi : i < n
  · simp only [radialWordLayer, dif_pos hi]
    by_contra! hn
    have ht := (lt_radialPrefixLength_iff radius hr _ ⟨i, hi⟩).mp hn
    exact ht.not_ge (radialLayerNumber_start_le hL (hb ⟨i, hi⟩))
  · exact (radialPrefixLength_le radius _).trans (by omega)

end QuantumPercolation
