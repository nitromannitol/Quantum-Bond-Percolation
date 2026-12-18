import QuantumPercolation.StarCut

/-! Localizing each parent row by one successful child. -/

namespace QuantumPercolation
open Matrix Finite
noncomputable section
variable {d h D N : ℕ} {P : Finset (OddSite d)}
  {F O : Set P} {a : P → ℝ} {b : StarPatterns d} {z m t r : ℝ} {G : Finset P}

def GoodChildren (P : Finset (OddSite d)) (b : StarPatterns d) (F O : Set P)
    (G : Finset P) (h N : ℕ) (z m : ℝ) : Prop :=
  ∀ x : P, x ∉ G → ∃ Q : Finset (OddSite d), ∃ e : Q ⊆ P,
    Q.card = N ∧ (∀ i : Q, boxDistance P x (oddSetInclusion e i) ≤ h) ∧ (∀ i : P, 4*boxDistance P x i < h → i.val ∈ Q) ∧
    boxTest Q b (oddSetInclusion e ⁻¹' O) (oddSetInclusion e ⁻¹' Fᶜ) h z m

theorem GoodChildren.at_site (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (ht : t ∈ testWindow h z) (x : P) (hx : x ∉ G) :
    ∃ Q : Finset (OddSite d), ∃ e : Q ⊆ P, ∃ y : Q, ∃ R : Matrix Q Q ℝ,
      oddSetInclusion e y = x ∧ Fintype.card Q = N ∧
      (∀ i : Q, boxDistance P x (oddSetInclusion e i) ≤ h) ∧
      ParentCut (boxDistance P) (gram (starIncidence P b)) R
        (innerRegion (boxDistance P) F h x) F O Fᶜ a (oddSetInclusion e) y
        ((2*(d:ℝ))^2) t ((h:ℝ)^beta) m (h/8) := by
  obtain ⟨Q,e,hN,hq,hm,htest⟩ := hgood x hx
  have hd : boxDistance P x x = 0 := cellDist_self _
  let y : Q := ⟨x.val,hm x (by omega)⟩
  obtain ⟨R,hR⟩ := star_parent_cut e y hs diam hm ho ha haO haF ht htest
  exact ⟨Q,e,y,R,rfl,by simpa using hN,hq,hR⟩

theorem GoodChildren.contraction (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h) (hd : 0 < d)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (ht : t ∈ testWindow h z) (hr : r ≤ m) (hr₀ : 0 ≤ r)
    (hc : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m r (h/8) ≤ 1/2) :
    LocalContraction (boxDistance P) G h (oddSquare (starIncidence P b) a)
      (commonSpace (gram (starIncidence P b)) O Fᶜ) t r := by
  intro v hv x hx he φ hp
  obtain ⟨Q,e,y,R,rfl,hN,_,hy⟩ := hgood.at_site hs diam ho ha haO haF ht x hx
  have hg : 1 ≤ (2*(d:ℝ))^2 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact one_le_pow₀ (by linarith)
  rw [← hN] at hc
  refine (hy.symmetric hg hr hr₀ hp hv ?_).trans
    (mul_le_mul_of_nonneg_right hc (fieldMax_nonneg _ _))
  intro i hi
  apply he
  have hl := inner_margin (d := boxDistance P) (fun _ _ _ => cellDist_triangle _ _ _)
    diam hs hi (j := i) (by rw [show boxDistance P i i = 0 from cellDist_self _]; decide)
  omega

end
end QuantumPercolation
