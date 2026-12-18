import QuantumPercolation.CellOperator

/-! Range one of the odd block, including the different labels at a single cell. -/

namespace QuantumPercolation
open LatticeProb
variable {d : ℕ} (ω : Config d)

theorem adjacency_congr_near {u v : Site d → ℂ} {x : Site d}
    (h : ∀ y, latticeDist x y ≤ 1 → u y = v y) :
    adjacency ω u x = adjacency ω v x := by
  unfold adjacency
  apply Finset.sum_congr rfl
  intro i _
  have hp : latticeDist x (x + unit i) ≤ 1 := by
    rw [latticeDist_le_iff]
    intro j
    simp only [Pi.add_apply, unit, Pi.single_apply]
    split <;> omega
  have hm : latticeDist x (x - unit i) ≤ 1 := by
    rw [latticeDist_le_iff]
    intro j
    simp only [Pi.sub_apply, unit, Pi.single_apply]
    split <;> omega
  rw [h _ hp, h _ hm]

theorem cellOperator_congr_near {u v : Waves (CellIndex d)} {x : CellIndex d}
    (h : ∀ y, cellDist x y ≤ 1 → u y = v y) :
    cellOperator ω u x = cellOperator ω v x := by
  rw [cellOperator_apply, cellOperator_apply]
  apply adjacency_congr_near
  intro z hz
  apply adjacency_congr_near
  intro y hy
  by_cases he : y ∈ Set.range (oddEmbedding d)
  · obtain ⟨a,rfl⟩ := he
    rw [extendSites_apply, extendSites_apply]
    apply h
    apply cellDist_le_one
    exact (latticeDist_triangle _ z _).trans (Nat.add_le_add hz hy)
  · rw [extendSites_zero _ _ he, extendSites_zero _ _ he]

theorem cellOperator_delta_zero {x y : CellIndex d} (h : 1 < cellDist x y) :
    cellOperator ω (delta y) x = 0 := by
  have he : cellOperator ω (delta y) x = cellOperator ω 0 x := by
    apply cellOperator_congr_near
    intro z hz
    have hzy : z ≠ y := by rintro rfl; omega
    simp [delta, hzy]
  rw [he, map_zero]
  rfl

end QuantumPercolation
