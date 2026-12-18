import QuantumPercolation.EdgeNeighbors

/-! The one-step neighborhood in the lattice projection estimate. -/
namespace QuantumPercolation
open LatticeProb
noncomputable section
variable {d : ℕ}

theorem incident_dist {x y : Site d} (hy : y ∈ incidentSites x) : latticeDist x y ≤ 1 := by
  rw [latticeDist_le_iff]
  intro i
  simp only [incidentSites,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hy
  rcases hy with rfl | ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩
  · simp
  · simp only [Pi.add_apply,unit,Pi.single_apply]
    split <;> omega
  · simp only [Pi.sub_apply,unit,Pi.single_apply]
    split <;> omega

theorem oddNeighbors_card (x : Site d) : (oddNeighbors x).card ≤ 1 + 2*d := by
  have hi := Finset.card_image_le (s := Finset.univ) (f := fun i : Fin d => x + unit i)
  have hj := Finset.card_image_le (s := Finset.univ) (f := fun i : Fin d => x - unit i)
  simp only [Finset.card_univ,Fintype.card_fin] at hi hj
  have hm : (oddNeighbors x).card ≤ (incidentSites x).card := by
    rw [← Finset.card_map (f := oddEmbedding d)]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
    exact mem_oddNeighbors.mp hi
  refine hm.trans ((Finset.card_insert_le _ _).trans ?_)
  exact (Nat.add_le_add_right (Finset.card_union_le _ _) 1).trans (by omega)

theorem incident_pair {x y : Site d} {i j : CellIndex d}
    (hi : i ∈ oddNeighbors x) (hj : j ∈ oddNeighbors y) :
    latticeDist x y ≤ 2 * cellDist i j + 3 := by
  have hx := incident_dist (mem_oddNeighbors.mp hi)
  have hy := incident_dist (mem_oddNeighbors.mp hj)
  rw [latticeDist_comm] at hy
  have hm : latticeDist (oddEmbedding d i) (oddEmbedding d j) ≤ 2*cellDist i j+1 :=
    latticeDist_siteOfCell i j
  have h₁ := latticeDist_triangle x (oddEmbedding d i) y
  have h₂ := latticeDist_triangle (oddEmbedding d i) (oddEmbedding d j) y
  omega

def latticeRadius (R : CellIndex d → ℕ) (x : Site d) := 3 + 2 * (oddNeighbors x).sup R

end
end QuantumPercolation
