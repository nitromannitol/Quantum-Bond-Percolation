import QuantumPercolation.ActualChildren
import QuantumPercolation.Finite.ParentTestSets
import QuantumPercolation.ResponseScale

/-! The old local contraction for every enlarged completion of a ready parent. -/

namespace QuantumPercolation
open LatticeProb Finite Filter Relation

theorem eventually_child_margin :
    ∀ᶠ h : ℕ in atTop, 8*⌊(h : ℝ)^(4/5:ℝ)⌋₊ + 16 ≤ h := by
  filter_upwards [eventually_ge_atTop 32,tendsto_natCast_atTop_atTop.eventually
    (eventually_rpow_dominate (by norm_num : (4/5:ℝ) < 1)
      (by norm_num : (0:ℝ) < 1/16))] with h hh he
  rw [Real.rpow_one] at he
  have hl : (32:ℝ) ≤ h := by exact_mod_cast hh
  have hb := Nat.floor_le (by positivity : 0 ≤ (h:ℝ)^(4/5:ℝ))
  exact_mod_cast (show (8:ℝ)*⌊(h:ℝ)^(4/5:ℝ)⌋₊ + 16 ≤ h by linarith)

theorem eventually_actual_contraction {d : ℕ} (hd : 0 < d) :
    ∀ᶠ h : ℕ in atTop, ∀ (c : Site d) (s : ℕ), h ≤ s →
      ∀ (F F' : Set (CellIndex d)), F ⊆ F' →
      (∀ x y : F, EqvGen (FrozenStep cellDist F) x y →
        cellDist x.val y.val ≤ ⌊(h:ℝ)^(4/5:ℝ)⌋₊) →
      ∀ (shape : CellIndex d → Star d) (sample : CellIndex d → Bool)
        (G : Finset (CellIndex d)) (z m : ℝ), m ≤ 1 → rateLoss h ≤ m →
      let C := cellBox c s
      let Q := oddCellSet C
      let B := starIncidence Q (fun i => shape ((cellEquiv d).symm i))
      (∀ i ∈ C, i ∈ badSiteUnion (scaleChildBox h) (failedActivationTest shape h z m F sample) →
        i ∈ G) →
      ∀ a : Q → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i ∈ testOccupied C F' sample, a i = 1) →
        (∀ i ∉ testOccupied C F' sample, i ∉ testFree C F' → a i = 0) →
        ∀ t ∈ testWindow h z, LocalContraction (boxDistance Q)
          (parentExceptionalColumns C G) h (oddSquare B a)
          (commonSpace (gram B) (testOccupied C F sample) (testFree C F)) t (m-rateLoss h) := by
  filter_upwards [eventually_ge_atTop 1,eventually_child_margin,
    eventually_contraction_cost d ((2*(d:ℝ))^2)] with h hh hmargin hcost
  intro c s hs F F' hFF hdiam shape sample G z m hm hr C Q B hG a ha ho hf t ht
  have hgood := goodChildren_of_badSiteUnion hd hh hs c F shape sample z m
    (parentExceptionalColumns C G) (fun i hi => (mem_parentExceptionalColumns C G i).mpr
      (hG _ (mem_oddCellSet_iff.mp i.property) hi))
  have he : (testFree C F)ᶜ = {i : Q | (cellEquiv d).symm i.val ∈ F} := by
    ext i
    simp [testFree]
    rfl
  have hs' := parent_frozenLabel_diameter C F hdiam
  dsimp only at hs'
  rw [← he] at hs'
  obtain ⟨hao,haf⟩ := test_compatible_of_subset C hFF sample a ho hf
  have hh' := hgood.contraction hmargin hd hs' (fun i hi hn => hn hi.1)
    ha hao (fun i hi hn => haf i hn hi) ht (sub_le_self _ (rateLoss_nonneg _))
    (sub_nonneg.mpr hr) (hcost m hm)
  rw [compl_compl] at hh'
  exact hh'

end QuantumPercolation
