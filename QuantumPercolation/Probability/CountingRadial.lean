import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.Ring.Nat

/-! Exact radial ranges for the consecutive Section 5 strip exposures. -/

namespace QuantumPercolation

variable {α : Type*}

/-- Old-free sites with radius in the half-open strip `[b, b+width)`. -/
def radialStrip (free : Finset α) (radius : α → ℕ) (b width : ℕ) : Finset α :=
  free.filter (fun x => b ≤ radius x ∧ radius x < b + width)

theorem mem_radialStrip {free : Finset α} {radius : α → ℕ} {b width : ℕ} {x : α} :
    x ∈ radialStrip free radius b width ↔ x ∈ free ∧ b ≤ radius x ∧ radius x < b + width :=
  Finset.mem_filter

theorem radialStrip_disjoint (free : Finset α) (radius : α → ℕ) (b width : ℕ)
    {j k : ℕ} (h : j ≠ k) :
    Disjoint (radialStrip free radius (b + j * width) width)
      (radialStrip free radius (b + k * width) width) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨_, hj₀, hj₁⟩ := mem_radialStrip.mp hx
  obtain ⟨_, hk₀, hk₁⟩ := mem_radialStrip.mp hy
  rcases lt_or_gt_of_ne h with hjk | hkj
  · have hmul := Nat.mul_le_mul_right width hjk
    rw [Nat.succ_mul] at hmul
    omega
  · have hmul := Nat.mul_le_mul_right width hkj
    rw [Nat.succ_mul] at hmul
    omega

/-- The first N disjoint strips expose exactly one contiguous range,
with no extra outer layer and no gaps at strip boundaries. -/
theorem radialStrip_biUnion [DecidableEq α]
    (free : Finset α) (radius : α → ℕ) (b width N : ℕ) (hw : 0 < width) :
    ((Finset.range N).biUnion fun j => radialStrip free radius (b + j * width) width) =
      radialStrip free radius b (N * width) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_radialStrip]
  constructor
  · rintro ⟨j, hj, hfree, hlo, hhi⟩
    have hmul := Nat.mul_le_mul_right width hj
    rw [Nat.succ_mul] at hmul
    exact ⟨hfree, by omega, by omega⟩
  · rintro ⟨hfree, hlo, hhi⟩
    let j := (radius x - b) / width
    have hlt : radius x - b < N * width := by omega
    have hj : j < N := (Nat.div_lt_iff_lt_mul hw).2 hlt
    have hlo' : j * width ≤ radius x - b := Nat.div_mul_le_self _ _
    have hhi' : radius x - b < (j + 1) * width :=
      (Nat.div_lt_iff_lt_mul hw).1 (Nat.lt_succ_self j)
    rw [Nat.succ_mul] at hhi'
    exact ⟨j, hj, hfree, by omega, by omega⟩

/-- Corollary 5.2 exposes exactly the free sites with radius in
`[b,b+ρ⁵⁹)`. For `b=1` the radius-zero exceptional sites are exposed first. -/
theorem radialStrip_shells [DecidableEq α] (free : Finset α) (radius : α → ℕ)
    (b ρ : ℕ) (hρ : 0 < ρ) :
    ((Finset.range (ρ ^ 15)).biUnion fun j =>
      radialStrip free radius (b + j * (ρ ^ 44)) (ρ ^ 44)) =
      radialStrip free radius b (ρ ^ 59) := by
  simp only [radialStrip_biUnion free radius b (ρ ^ 44) (ρ ^ 15) (pow_pos hρ _), ← pow_add]

end QuantumPercolation
