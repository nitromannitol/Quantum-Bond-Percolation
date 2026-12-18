import QuantumPercolation.Finite.CellIncidence
import QuantumPercolation.Finite.IncidenceRestriction
import QuantumPercolation.Finite.OddSquareNorm

/-! The deterministic initial-scale gap on the actual finite cells. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix
open scoped Matrix

/-- Fix the label and the coordinates transverse to the first axis. -/
abbrev AxisLine (d s : ℕ) := (Fin d → Fin s) × OddLabel (d + 1)

/-- The first index on each path is one exterior cell below the box. -/
def axisCell {d s : ℕ} (n : Site (d + 1)) (p : AxisLine d s × Fin (s + 1)) :
    CellIndex (d + 1) :=
  (Fin.cons (n 0 + (p.2.val : ℤ) - 1) (fun i => n i.succ + (p.1.1 i).val), p.1.2)

theorem axisCell_injective {d s : ℕ} (n : Site (d + 1)) :
    Function.Injective (axisCell (s := s) n) := by
  intro x y h
  have hh := congrArg Prod.fst h
  apply Prod.ext
  · apply Prod.ext
    · funext i
      apply Fin.ext
      have hi := congrFun hh i.succ
      simp [axisCell] at hi
      omega
    · exact congrArg (fun z : CellIndex (d + 1) => z.2) h
  · apply Fin.ext
    have hi := congrFun hh (0 : Fin (d + 1))
    simp [axisCell] at hi
    omega

/-- The axis paths embedded in the odd lattice, before restricting to
the box's interior columns. -/
def axisOddEmbedding {d s : ℕ} (n : Site (d + 1)) :
    AxisLine d s × Fin (s + 1) ↪ OddSite (d + 1) :=
  ⟨fun p => siteOfCell (axisCell n p), (cellEquiv (d + 1)).injective.comp (axisCell_injective n)⟩

/-- The odd sites of the box and its single exterior first-coordinate
layer. -/
def axisOddSet {d : ℕ} (n : Site (d + 1)) (s : ℕ) : Finset (OddSite (d + 1)) :=
  Finset.univ.map (axisOddEmbedding (s := s) n)

theorem axisOddEmbedding_step {d s : ℕ} (n : Site (d + 1)) (l : AxisLine d s) (j : Fin s) :
    (axisOddEmbedding n (l, j.succ)).val =
      (axisOddEmbedding n (l, j.castSucc)).val + 2 • unit (0 : Fin (d + 1)) := by
  funext i
  change (siteOfCell (axisCell n (l, j.succ))).val i =
    ((siteOfCell (axisCell n (l, j.castSucc))).val + 2 • unit (0 : Fin (d + 1))) i
  rw [Pi.add_apply, siteOfCell_apply, siteOfCell_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [axisCell, unit]
    omega
  · simp [axisCell, unit]

theorem oddCellSet_subset_axisOddSet {d : ℕ} (n : Site (d + 1)) (s : ℕ) :
    oddCellSet (cellBox n s) ⊆ axisOddSet n s := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hx
  change cellEquiv (d + 1) z = x at hzx
  have hb := (mem_cellBox n s z).mp hz
  let l : AxisLine d s := (fun i => ⟨(z.1 i.succ - n i.succ).toNat, by
    have hi := hb i.succ
    omega⟩, z.2)
  let j : Fin (s + 1) := ⟨(z.1 0 - n 0 + 1).toNat, by
    have hi := hb 0
    omega⟩
  apply Finset.mem_map.mpr
  refine ⟨(l, j), Finset.mem_univ _, ?_⟩
  rw [← hzx]
  change cellEquiv (d + 1) (axisCell n (l, j)) = cellEquiv (d + 1) z
  apply congrArg (cellEquiv (d + 1))
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · have hi := hb 0
      simp [axisCell, j]
      omega
    · have hi := hb i.succ
      simp [axisCell, l]
      omega
  · rfl

theorem axisOddEmbedding_zero_not_mem {d s : ℕ} (n : Site (d + 1)) (l : AxisLine d s) :
    axisOddEmbedding n (l, 0) ∉ oddCellSet (cellBox n s) := by
  intro hx
  obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hx
  have he : z = axisCell n (l, 0) := (cellEquiv (d + 1)).injective hzx
  have h := (mem_cellBox n s z).mp hz 0
  rw [he] at h
  simpa [axisCell] using h.1

/-- The full-pattern Gram form on the actual side-s odd box has the
Dirichlet deficit s⁻². -/
theorem full_starGram_cellBox_form_le {d : ℕ} (n : Site (d + 1)) {s : ℕ} (hs : 0 < s)
    (v : oddCellSet (cellBox n s) → ℝ) :
    (gram (starIncidence (oddCellSet (cellBox n s)) (fun _ _ => true))).toQuadraticForm' v ≤
      ((2 * (d + 1 : ℕ) : ℝ)^2 - ((s : ℝ)^2)⁻¹) * ∑ i, (v i)^2 := by
  let Q := oddCellSet (cellBox n s)
  let Q' := axisOddSet n s
  let emb : Q ↪ Q' := oddSetInclusion (oddCellSet_subset_axisOddSet n s)
  let p : AxisLine d s × Fin (s + 1) ↪ Q' :=
    ⟨fun u => ⟨axisOddEmbedding n u, Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩,
      fun a b h => (axisOddEmbedding n).injective (congrArg Subtype.val h)⟩
  let f := Function.extend emb v 0
  let K := gram (starIncidence Q' (fun _ _ => true))
  let Γ := (2 * (d + 1 : ℕ) : ℝ)^2
  have hk : K.IsSymm := gram_transpose _
  have hk0 (i j : Q') : 0 ≤ K i j :=
    gram_nonneg _ (starIncidence_nonneg Q' _) i j
  have hp0 l : f (p (l, 0)) = 0 := by
    apply Function.extend_apply'
    rintro ⟨z, hz⟩
    have he : z.val = axisOddEmbedding n (l, 0) := congrArg Subtype.val hz
    exact axisOddEmbedding_zero_not_mem n l (he ▸ z.property)
  have hpOff (j : Q') (hj : j ∉ Set.range p) : f j = 0 := by
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp j.property
    exact (hj ⟨u, Subtype.ext hu⟩).elim
  have hpStep (l : AxisLine d s) (j : Fin s) : 1 ≤ K (p (l, j.castSucc)) (p (l, j.succ)) :=
    starGram_allOpen_axis_ge_one Q' _ _ 0 (axisOddEmbedding_step n l j)
  have h := dirichlet_le_of_parallel_paths K hk hk0 Γ (starGram_row_sum_le Q' _)
    p f hp0 hpOff hpStep
  have hquad : K.toQuadraticForm' f = (gram (starIncidence Q (fun _ _ => true))).toQuadraticForm' v := by
    rw [show f = Function.extend emb v 0 from rfl, matrixQuadratic_extend_zero]
    rw [← starGram_eq_submatrix (oddCellSet_subset_axisOddSet n s)]
  have hdiff : (Γ • (1 : Matrix Q' Q' ℝ) - K).toQuadraticForm' f =
      Γ * ∑ i, (f i)^2 - K.toQuadraticForm' f := by
    rw [matrixQuadratic_apply, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, matrixQuadratic_apply]
    simp [dotProduct, pow_two]
  rw [hdiff, hquad, show ∑ i, (f i)^2 = ∑ i, (v i)^2 from sum_sq_extend_zero emb v] at h
  have h' : (∑ i, (v i)^2) / (s : ℝ)^2 ≤
      Γ * ∑ i, (v i)^2 - (gram (starIncidence Q (fun _ _ => true))).toQuadraticForm' v := by
    apply (div_le_iff₀ (by positivity : 0 < (s : ℝ)^2)).mpr
    rw [mul_comm]
    exact h
  rw [div_eq_inv_mul] at h'
  change (gram (starIncidence Q (fun _ _ => true))).toQuadraticForm' v ≤ _
  linarith

/-- The deterministic initial-scale norm bound for the odd matrix with
every choice of activations in the unit cube. -/
theorem norm_oddSquare_cellBox_le {d : ℕ} (n : Site (d + 1)) {s : ℕ} (hs : 0 < s)
    (b : StarPatterns (d + 1)) (a : oddCellSet (cellBox n s) → ℝ) (ha : ∀ i, a i ≤ 1) :
    ‖(oddSquare (starIncidence (oddCellSet (cellBox n s)) b) a).toEuclideanLin.toContinuousLinearMap‖ ≤
      (2 * (d + 1 : ℕ) : ℝ)^2 - ((s : ℝ)^2)⁻¹ := by
  let Q := oddCellSet (cellBox n s)
  have hfull (y : evenNeighbors Q) (x : Q) :
      starIncidence Q b y x ≤ starIncidence Q (fun _ _ => true) y x := by
    simp only [starIncidence_apply_incidenceDirection]
    cases incidenceDirection Q y x with
    | none => rfl
    | some k => by_cases hb : b x.val k = true <;> simp [hb]
  have hs' : (1 : ℝ) ≤ (s : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hs)
  have hC : 0 ≤ (2 * (d + 1 : ℕ) : ℝ)^2 - ((s : ℝ)^2)⁻¹ := by
    have hi : ((s : ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs'
    have hd : 1 ≤ (2 * (d + 1 : ℕ) : ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * (d + 1) by omega))
    exact sub_nonneg.mpr (hi.trans hd)
  exact norm_oddSquare_le_of_full_gram_form _ _ (starIncidence_nonneg Q b) hfull ha hC
    (full_starGram_cellBox_form_le n hs)

end QuantumPercolation.Finite
