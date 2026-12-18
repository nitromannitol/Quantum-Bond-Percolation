import QuantumPercolation.GoodChildren

/-! The local free-field bound at each site with a successful child. -/

namespace QuantumPercolation
open Matrix Finite
noncomputable section
variable {d h D N : ℕ} {P : Finset (OddSite d)}
  {F O : Set P} {a : P → ℝ} {b : StarPatterns d} {z m t r : ℝ} {G : Finset P}


def boxBall (x : P) (s : ℕ) := Finset.univ.filter fun i => boxDistance P x i ≤ s

theorem GoodChildren.free_bound (hgood : GoodChildren P b F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) F i =
      frozenLabel (boxDistance P) F j → boxDistance P i j ≤ D)
    (ho : O ⊆ F) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (haO : ∀ i ∈ O, a i = 1) (haF : ∀ i ∈ F, i ∉ O → a i = 0)
    (hd : 0 < d) (ht : t ∈ testWindow h z) (ht₁ : 1 ≤ t) (hm : 0 ≤ m)
    {C δ : ℝ} (hc : forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) ≤ C / (4*((2*(d:ℝ))^2)))
    (hz : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m 0 (h/8) ≤ δ)
    {E B : Finset P} (hB : (B : Set P) = F)
    (hE : ∀ i ∈ E, i ∉ G ∧ i ∉ F)
    :
    FreeSiteBound (gram (starIncidence P b)) t C ((2*(d:ℝ))^2) δ E B
      (fun x => boxBall x h) (fun x => boxBall x (2*h)) a := by
  intro x hx v
  obtain ⟨hg,hf⟩ := hE x hx
  obtain ⟨Q,e,y,R,rfl,hN,hq,hy⟩ := hgood.at_site hs diam ho ha haO haF ht x hg
  have hΓ : 1 ≤ (2*(d:ℝ))^2 := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact one_le_pow₀ (by linarith)
  have hQ (i : Q) : oddSetInclusion e i ∈ boxBall (oddSetInclusion e y) h :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq i⟩
  have hW (i : Q) (hi : oddSetInclusion e i ∉ F) :
      oddSetInclusion e i ∈ boxBall (oddSetInclusion e y) (2*h) \ B := by
    rw [← hB] at hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hq i).trans
      (by omega)⟩, hi⟩
  have h := hy.field (v := v) (φ := fun _ => 0) hΓ ht₁ hm le_rfl
    (fun _ _ => by simp) (Or.inl hf) hQ hW
  have he (u : P → ℝ) : weightField 0 (fun _ => 0) u = u := by ext; simp [weightField]
  rw [he,he,hN,zero_mul,Real.exp_zero,one_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hc (fieldMax_nonneg _ _))
    (mul_le_mul_of_nonneg_right hz (fieldMax_nonneg _ _)))

end
end QuantumPercolation
