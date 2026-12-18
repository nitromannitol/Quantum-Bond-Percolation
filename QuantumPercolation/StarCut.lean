import QuantumPercolation.MakeCut
import QuantumPercolation.Finite.IncidenceRestriction

/-! The actual child test supplies a valid parent cut for every compatible activation. -/

namespace QuantumPercolation
open Matrix Finite
noncomputable section
variable {d h D : ℕ} {Q P : Finset (OddSite d)}
  {F O : Set P} {a : P → ℝ} {b : StarPatterns d} {z m t : ℝ}

def boxDistance (P : Finset (OddSite d)) (x y : P) := oddDistance x.val y.val

theorem star_parent_cut (hQ : Q ⊆ P) (x : Q) (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (margin : ∀ i : P, 4*oddDistance x.val i.val < h → i.val ∈ Q)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (ht : t ∈ testWindow h z)
    (htest : boxTest Q b (oddSetInclusion hQ ⁻¹' O) (oddSetInclusion hQ ⁻¹' Fᶜ) h z m) :
    ∃ R : Matrix Q Q ℝ, ParentCut (boxDistance P) (gram (starIncidence P b)) R
      (innerRegion (boxDistance P) F h (oddSetInclusion hQ x)) F O Fᶜ a
      (oddSetInclusion hQ) x ((2*(d:ℝ))^2) t ((h:ℝ)^beta) m (h/8) := by
  classical
  let e := oddSetInclusion hQ
  let S := innerRegion (boxDistance P) F h (e x)
  let c := cutActivation (e ⁻¹' S) (e ⁻¹' F) (a ∘ e)
  have hc (i : Q) (hi : e i ∈ F) : c i = a (e i) :=
    Set.indicator_of_mem (Set.mem_union_right _ (show i ∈ e ⁻¹' F from hi)) _
  have hoc (i : Q) (hi : e i ∈ O) : c i = 1 := (hc i (ho hi)).trans (haO _ hi)
  have hfc (i : Q) (hi : e i ∉ O) (hn : e i ∉ Fᶜ) : c i = 0 := by
    have hf : e i ∈ F := by simpa using hn
    exact (hc i hf).trans (haF _ hf hi)
  obtain ⟨R,hR,hb⟩ := htest c (cut_activation_mem (fun i => ha (e i))) hoc hfc t ht
  refine ⟨R,make_parent_cut e x (fun _ _ => cellDist_comm _ _)
    (fun _ _ _ => cellDist_triangle _ _ _) (fun _ => cellDist_self _) hs diam ?_
    (gram_transpose _) (fun _ _ => cellDist_le_one_of_starGram_ne_zero P b)
    (gram_nonneg _ (starIncidence_nonneg P b)) ?_ ha haO ho ?_ hb⟩
  · intro i hi
    exact ⟨⟨i.val,margin i hi⟩,Subtype.ext rfl⟩
  · unfold e
    rw [← starGram_eq_submatrix hQ b]
    exact starGram_row_sum_le Q b
  · unfold e
    rw [← starGram_eq_submatrix hQ b]
    exact hR

end
end QuantumPercolation
