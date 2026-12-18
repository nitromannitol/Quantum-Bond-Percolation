import QuantumPercolation.BoxRate
import QuantumPercolation.TranscendentalBox

/-! Pointwise odd-cell equations and finite truncations for solutions outside ℓ². -/
namespace QuantumPercolation.Finite
open LatticeProb ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {d : ℕ}

/-- Extend an arbitrary cell function by zero on the even sites. -/
def oddPointExtension (u : CellIndex d → ℂ) (x : Site d) : ℂ :=
  if h : IsOddSite x then u ((cellEquiv d).symm ⟨x,h⟩) else 0

@[simp] theorem oddPointExtension_apply (u : CellIndex d → ℂ) (x : CellIndex d) :
    oddPointExtension u (oddEmbedding d x) = u x := by
  change (if h : IsOddSite (siteOfCell x).val then
    u ((cellEquiv d).symm ⟨(siteOfCell x).val,h⟩) else 0) = u x
  rw [dif_pos (siteOfCell x).property]
  exact congrArg u ((cellEquiv d).symm_apply_apply x)

theorem oddPointExtension_zero (u : CellIndex d → ℂ) {x : Site d}
    (hx : x ∉ Set.range (oddEmbedding d)) : oddPointExtension u x = 0 := by
  apply dif_neg
  intro h
  exact hx ⟨(cellEquiv d).symm ⟨x,h⟩,
    congrArg Subtype.val ((cellEquiv d).apply_symm_apply ⟨x,h⟩)⟩

/-- The pointwise squared adjacency restricted to the odd sites. -/
def cellPointAction (ω : Config d) (u : CellIndex d → ℂ) (x : CellIndex d) : ℂ :=
  adjacency ω (adjacency ω (oddPointExtension u)) (siteOfCell x).val

theorem cellPointAction_eq_operator (ω : Config d) (u : Waves (CellIndex d))
    (x : CellIndex d) : cellPointAction ω u x = cellOperator ω u x := by
  rw [cellPointAction, cellOperator_apply]
  congr 2
  funext y
  by_cases hy : y ∈ Set.range (oddEmbedding d)
  · obtain ⟨a,rfl⟩ := hy
    rw [oddPointExtension_apply, extendSites_apply]
  · rw [oddPointExtension_zero u hy, extendSites_zero _ _ hy]

theorem cellPointAction_congr_near (ω : Config d) {u v : CellIndex d → ℂ}
    {x : CellIndex d} (h : ∀ y, cellDist x y ≤ 1 → u y = v y) :
    cellPointAction ω u x = cellPointAction ω v x := by
  unfold cellPointAction
  apply adjacency_congr_near
  intro z hz
  apply adjacency_congr_near
  intro y hy
  by_cases he : y ∈ Set.range (oddEmbedding d)
  · obtain ⟨a,rfl⟩ := he
    rw [oddPointExtension_apply, oddPointExtension_apply]
    apply h
    apply cellDist_le_one
    exact (latticeDist_triangle _ z _).trans (Nat.add_le_add hz hy)
  · rw [oddPointExtension_zero _ he, oddPointExtension_zero _ he]

/-- A finite sum of coordinate waves representing an arbitrary truncated function. -/
def truncateWave (Q : Finset (CellIndex d)) (u : CellIndex d → ℂ) :
    Waves (CellIndex d) := ∑ y ∈ Q, u y • delta y

theorem truncateWave_apply (Q : Finset (CellIndex d)) (u : CellIndex d → ℂ)
    (x : CellIndex d) : truncateWave Q u x = if x ∈ Q then u x else 0 := by
  classical
  rw [← inner_delta, truncateWave, inner_sum]
  simp only [inner_smul_right, inner_delta]
  simp only [delta, lp.coeFn_single, Pi.single_apply]
  by_cases hx : x ∈ Q
  · rw [if_pos hx, Finset.sum_eq_single_of_mem x hx]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
  · rw [if_neg hx]
    exact Finset.sum_eq_zero (fun y hy => by simp [show x ≠ y from fun e => hx (e.symm ▸ hy)])

theorem norm_truncateWave_le (Q : Finset (CellIndex d)) (u : CellIndex d → ℂ)
    {M : ℝ} (hM : ∀ x ∈ Q, ‖u x‖ ≤ M) :
    ‖truncateWave Q u‖ ≤ Q.card * M := by
  unfold truncateWave
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ x ∈ Q, M := by
      apply Finset.sum_le_sum
      intro x hx
      simpa [norm_smul, delta, lp.norm_single] using hM x hx
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- All one-step neighbors of a side-s box are within the radius-2s ball around
an anchor at distance at most s from the box center. -/
theorem boxNeighbor_mem_ball {x c y v : CellIndex d} {s : ℕ} (hs : 2 ≤ s)
    (hc : cellDist x c ≤ s) (hy : y ∈ centerBox c s) (hv : cellDist y v ≤ 1) :
    v ∈ cellBall x (2*s) := by
  apply (mem_cellBall (by omega)).mpr
  have hcy : cellDist c y ≤ s / 2 := by
    apply max_le
    · rw [latticeDist_le_iff]
      intro i
      have hi := (mem_centerBox c y s).mp hy i
      omega
    · split <;> omega
  have h₁ := cellDist_triangle x c y
  have h₂ := cellDist_triangle x y v
  omega

/-- A truncated pointwise solution satisfies the operator equation in a box
whose one-step neighborhood lies in the truncation. -/
theorem truncateWave_equation (ω : Config d) {u : CellIndex d → ℂ} {z : ℝ}
    (hu : ∀ x, cellPointAction ω u x = (z : ℂ) * u x)
    (Q R : Finset (CellIndex d)) (hnear : ∀ x ∈ Q, ∀ y, cellDist x y ≤ 1 → y ∈ R)
    (x : Q) : cellOperator ω (truncateWave R u) x.val =
      (z : ℂ) * truncateWave R u x.val := by
  rw [← cellPointAction_eq_operator, cellPointAction_congr_near ω (v := u)]
  · rw [hu, truncateWave_apply, if_pos (hnear _ x.property _ (by simp))]
  · intro y hy
    rw [truncateWave_apply, if_pos (hnear _ x.property _ hy)]

end
end QuantumPercolation.Finite
