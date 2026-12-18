import QuantumPercolation.ChildField
import QuantumPercolation.FieldEquation
import QuantumPercolation.Probability.ConditionalSelection

/-! Deterministic separation and source support at successive radial layers. -/

namespace QuantumPercolation
open Matrix Finite
variable {d h b j k : ℕ} {P : Finset (OddSite d)} {E : Finset P}
  {r : P → ℕ} {i x : P}

def layerStart (b h j : ℕ) := b + 10*h*j

def radialU {ι : Type} (E : Finset ι) (r : ι → ℕ) (b h j : ℕ) :=
  E.filter fun i => layerStart b h j ≤ r i

theorem layer_separation (hjk : j < k) : layerStart b h j + 10*h ≤ layerStart b h k := by
  unfold layerStart
  rw [add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hjk) _

theorem boxBall_mem {s : ℕ} : i ∈ boxBall x s ↔ boxDistance P x i ≤ s := by
  simp [boxBall]

theorem box_near (shape : StarPatterns d) (hh : 1 ≤ h) (hi : i ∈ boxBall x h)
    (y : P) (hk : gram (starIncidence P shape) i y ≠ 0) : y ∈ boxBall x (2*h) := by
  have he : boxDistance P x y ≤ boxDistance P x i + boxDistance P i y :=
    cellDist_triangle _ _ _
  have hn : boxDistance P i y ≤ 1 := cellDist_le_one_of_starGram_ne_zero P shape hk
  rw [boxBall_mem] at hi ⊢
  omega

theorem radial_previous (hr : ∀ i j, r i ≤ r j + boxDistance P j i)
    (hjk : j < k) (hx : r x < layerStart b h j + 2*h)
    (hi : i ∈ boxBall x (2*h)) : Disjoint (radialU E r b h k) (boxBall i (2*h)) := by
  apply Finset.disjoint_left.mpr
  intro y hy hm
  have hl := (Finset.mem_filter.mp hy).2
  rw [boxBall_mem] at hi hm
  have hs := layer_separation (b := b) (h := h) hjk
  have := hr y i
  have := hr i x
  omega

theorem radial_later (hr : ∀ i j, r i ≤ r j + boxDistance P i j)
    (hi : layerStart b h j + 2*h ≤ r i) :
    ∀ y ∈ boxBall i (2*h), y ∈ E → y ∈ radialU E r b h j := by
  intro y hy he
  rw [boxBall_mem] at hy
  exact Finset.mem_filter.mpr ⟨he,by have := hr i y; omega⟩

theorem radial_source (shape : StarPatterns d) (G : Finset P)
    (hr : ∀ i j, r i ≤ r j + boxDistance P i j) (hg : ∀ y ∈ G, r y = 0)
    (hi : 1 + 2*h ≤ r i) (hh : 1 ≤ h) :
    let B := starIncidence P shape
    let R := B.submatrix id (fun y : G => y.val)
    ∀ y ∈ boxBall i h, ∀ g, (B.transpose * R) y g = 0 := by
  intro B R y hy g
  change gram B y g.val = 0
  by_contra hn
  have hm := box_near shape hh hy g.val hn
  rw [boxBall_mem] at hm
  have hl := hr i g.val
  rw [hg _ g.property] at hl
  omega

end QuantumPercolation
