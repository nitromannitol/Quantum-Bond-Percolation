import QuantumPercolation.CellOperator
import QuantumPercolation.OddSquare

/-! Restriction to odd sites intertwines the square, for every configuration. -/
namespace QuantumPercolation
open LatticeProb
noncomputable section
variable {d : ℕ} (ω : Config d)

theorem oddEmbedding_odd (i : CellIndex d) : IsOddSite (oddEmbedding d i) :=
  (siteOfCell i).property

theorem mem_range_oddEmbedding (x : Site d) : x ∈ Set.range (oddEmbedding d) ↔ IsOddSite x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact oddEmbedding_odd i
  · intro hx
    exact ⟨(cellEquiv d).symm ⟨x,hx⟩,congrArg Subtype.val
      ((cellEquiv d).apply_symm_apply ⟨x,hx⟩)⟩

theorem extend_collect_odd (u : Waves (Site d)) :
    ⇑(extendSites (oddEmbedding d) (collectSites (oddEmbedding d) u)) = oddPart u := by
  funext x
  by_cases hx : x ∈ Set.range (oddEmbedding d)
  · obtain ⟨i,rfl⟩ := hx
    rw [extendSites_apply,collectSites_apply,oddPart,if_pos (oddEmbedding_odd i)]
  rw [extendSites_zero _ _ hx,oddPart,if_neg (mt (mem_range_oddEmbedding x).mpr hx)]

theorem odd_square_commute (u : Site d → ℂ) (x : Site d) :
    adjacency ω (adjacency ω (oddPart u)) x = oddPart (adjacency ω (adjacency ω u)) x := by
  rw [show adjacency ω (oddPart u) = _ from funext (adjacency_oddPart ω u)]
  by_cases hx : IsOddSite x <;> simp [oddPart,hx,adjacency]

theorem collect_square (u : Waves (Site d)) :
    cellOperator ω (collectSites (oddEmbedding d) u) =
      collectSites (oddEmbedding d) (adjacencyOp ω (adjacencyOp ω u)) := by
  apply lp.ext
  funext i
  have he (v : Waves (Site d)) : ⇑(adjacencyOp ω v) = adjacency ω v := funext (adjacencyOp_apply ω v)
  rw [cellOperator_apply,extend_collect_odd,odd_square_commute,oddPart,if_pos (siteOfCell i).property,
    collectSites_apply,he,he]
  rfl

theorem extend_square (v : Waves (CellIndex d)) :
    adjacencyOp ω (adjacencyOp ω (extendSites (oddEmbedding d) v)) =
      extendSites (oddEmbedding d) (cellOperator ω v) := by
  have hv : collectSites (oddEmbedding d) (extendSites (oddEmbedding d) v) = v := by
    apply lp.ext
    funext i
    rw [collectSites_apply,extendSites_apply]
  have he := extend_collect_odd (extendSites (oddEmbedding d) v)
  rw [hv] at he
  have hh := collect_square ω (extendSites (oddEmbedding d) v)
  rw [hv] at hh
  rw [hh]
  apply lp.ext
  rw [extend_collect_odd]
  have ha (u : Waves (Site d)) : ⇑(adjacencyOp ω u) = adjacency ω u := funext (adjacencyOp_apply ω u)
  rw [ha,ha]
  exact (congrArg (fun f => adjacency ω (adjacency ω f)) he).trans (funext (odd_square_commute ω _))

end
end QuantumPercolation
