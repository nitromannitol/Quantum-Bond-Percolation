import QuantumPercolation.Probability.CountingRadialContraction
import QuantumPercolation.Probability.CountingFixedBackground

/-! Corollary 5.2 for the actual parent background, with prescribed
frozen and exceptional bits clamped throughout the count. -/

namespace QuantumPercolation
open Matrix Finite FiniteLaw
open scoped Matrix

variable {d h D N : ℕ} {P : Finset (OddSite d)} {E F G J : Finset P}
  {r : P → ℕ} {shape : StarPatterns d} {O : Set P} {z m t C δ : ℝ}

theorem prob_radial_prescribed_interior_count_dependence_le
    (hgood : GoodChildren P shape F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) (F : Set P) i =
      frozenLabel (boxDistance P) (F : Set P) j → boxDistance P i j ≤ D)
    (ho : O ⊆ (F : Set P)) (hd : 0 < d) (ht : t ∈ testWindow h z)
    (ht₁ : 1 ≤ t) (htrans : Transcendental ℚ t) (hm : 0 ≤ m)
    (hc : forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) ≤ C / (4*((2*(d:ℝ))^2)))
    (hz : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m 0 (h/8) ≤ δ)
    (hC : 1 ≤ C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2)
    (hsmall : 2 * δ * C * (1 + 2 * C) ≤ 1 / 2)
    (hsmall' : 12*C^2*Real.sqrt δ ≤ 1) (hη : 144*(Fintype.card P : ℝ)*C^4*δ < 1)
    (hE : ∀ i ∈ E, i ∉ G ∧ i ∉ F) (hJ : J ⊆ G)
    (hr : ∀ i j, r i ≤ r j + boxDistance P i j) (hg : ∀ y ∈ G, r y = 0)
    (start : ℕ) (hb : 1 ≤ start) (hh : 1 ≤ h)
    (ρ k : ℕ) (hρ : 4 ≤ ρ) (hρ' : Real.exp (3 / 2) ≤ (ρ : ℝ))
    (hk : k ≤ ρ ^ 16) (hG : J.card ≤ k)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (hgap : k * (Real.sqrt δ + 2 * δ * C) < 1 / (4 * C))
    (hwidth : 10*h*ρ^43 ≤ ρ^44) (hball : ∀ x : P, (boxBall x (2*h)).card ≤ ρ)
    (fixed : P → Bool) (hfixed : ∀ i ∉ E, bitActivation (fixed i) = binaryActivation O i)
    (q : unitInterval) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
    (hqρ : 1 + 2 * Real.sqrt (((q : ℝ) * (1 - (q : ℝ)))⁻¹) ≤ (ρ : ℝ)) :
    let B := starIncidence P shape
    let R := B.submatrix id (fun i : J => i.val)
    let active := E.filter fun i => start ≤ r i
    let count := restoredBitCount B R t ∘ fixedOutside active fixed
    let old := Finset.univ \ active
    let seen := old ∪ radialStrip E r start (ρ^59)
    (product (fun _ : P => bernoulli q q.2.1 q.2.2)).prob
      (fun sample => count (fillFree seen sample true) ≠ count (fillFree seen sample false)) ≤
        Real.exp (-3 * ((ρ ^ 15 : ℕ) : ℝ)) := by
  classical
  intro B R active count old seen
  have hactive : active ⊆ E := Finset.filter_subset _ _
  have hold (i : P) : i ∈ old ↔ i ∉ E ∨ r i < start := by
    change i ∈ Finset.univ \ E.filter (fun i => start ≤ r i) ↔ _
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, not_and_or, not_le]
  have hcount : Monotone count :=
    (restoredBitCount_mono B R t).comp (fixedOutside_mono active fixed)
  have hinitial (sample : P → Bool) : (completionWidth count old sample : ℝ) ≤ (ρ : ℝ)^16 := by
    let a := bitActivation ∘ fixedOutside active fixed (fillFree old sample false)
    let a' := bitActivation ∘ fixedOutside active fixed (fillFree old sample true)
    have hmem (v : P → Bool) (i : P) : bitActivation (fixedOutside active fixed v i) ∈ Set.Icc (0 : ℝ) 1 := by
      cases fixedOutside active fixed v i <;> simp [bitActivation]
    have hctrl (v : P → Bool) :=
      hgood.background_control hs diam ho hd ht ht₁ htrans hm hc hz hδ.le
        (by linarith) hE (hmem v) (fun i hi => by
          simpa only [fixedOutside, if_neg (show i ∉ active from fun h => hi (hactive h))] using hfixed i hi)
    have h₀ := hctrl (fillFree old sample false)
    have h₁ := hctrl (fillFree old sample true)
    have he := strictCountAbove_restore_binary_sub_le B J t a a' h₀.2.1 h₁.2.1
      (h₁.2.2.trans h₀.2.2.symm)
    rw [evenSquare_add, evenSquare_add, evenSquare_binary_eq_restricted_mul_transpose] at he
    change (strictCountAbove (evenSquare B a' + R * R.transpose) t -
      strictCountAbove (evenSquare B a + R * R.transpose) t) ≤ J.card at he
    have h := he.trans (hG.trans hk)
    exact_mod_cast h
  have hstep (j : ℕ) (hj : j < ρ^15) (sample : P → Bool) :
      (stripTransition (radialStrip E r (start + j * (ρ^44)) (ρ^44)) sample q.2.1 q.2.2).expect
          (fun after => (completionWidth count
            (radialRevealSet old E r start (ρ^44) (j+1)) after : ℝ)) ≤
        (completionWidth count (radialRevealSet old E r start (ρ^44) j) sample : ℝ) *
          ((ρ : ℝ)^3)⁻¹ := by
    let oldj := radialRevealSet old E r start (ρ^44) j
    let strip := radialStrip E r (start + j*ρ^44) (ρ^44)
    have holdj (i : P) : i ∈ oldj ↔ i ∉ E ∨ r i < start + j*ρ^44 :=
      mem_radialRevealSet_iff E old r start (ρ^44) j (by positivity) hold i
    have hstrip : strip ⊆ active := fun i hi => by
      obtain ⟨hiE, hlo, _⟩ := mem_radialStrip.mp hi
      exact Finset.mem_filter.mpr ⟨hiE, by omega⟩
    rw [radialRevealSet_succ]
    exact expect_fixedOutside_strip_width_le (restoredBitCount B R t) active oldj strip hstrip
      (fun i hi => (holdj i).mpr (by
        by_cases he : i ∈ E
        · exact Or.inr (by
            have hlt : r i < start := by
              by_contra! h
              exact hi (Finset.mem_filter.mpr ⟨he,h⟩)
            omega)
        · exact Or.inl he)) fixed sample q.2.1 q.2.2 _
      (expect_radial_strip_width_le hgood hs diam ho hd ht ht₁ htrans hm hc hz
        hC hδ hδ₁ hsmall hsmall' hη hE hJ hr hg (by omega) hh ρ k (by omega)
        hk hG hlarge hgap hwidth hball oldj holdj (fixedOutside active fixed sample)
        (fun i hi => by simpa only [fixedOutside, if_neg (show i ∉ active from fun h => hi (hactive h))] using hfixed i hi)
        hq₀ hq₁ hqρ)
  have hprob := prob_radial_count_dependence_product_le q count hcount old E r start ρ
    (C := 1) (volume := (ρ : ℝ)^16) (m := 16) hρ'
    (by exact_mod_cast (show 1 ≤ ρ by omega))
    (by have := Nat.pow_le_pow_left hρ 15; omega) (by simp) hinitial hstep
  apply le_trans (FiniteLaw.prob_mono _ _) hprob
  intro sample hf
  refine ⟨fillFree seen sample true, ?_, hf⟩
  intro i hi
  exact if_pos hi

/-- The actual parent application starts just after the exceptional sites. -/
theorem prob_radial_fixed_background_count_dependence_le
    (hgood : GoodChildren P shape F O G h N z m)
    (hs : 8*D + 16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel (boxDistance P) (F : Set P) i =
      frozenLabel (boxDistance P) (F : Set P) j → boxDistance P i j ≤ D)
    (ho : O ⊆ (F : Set P)) (hd : 0 < d) (ht : t ∈ testWindow h z)
    (ht₁ : 1 ≤ t) (htrans : Transcendental ℚ t) (hm : 0 ≤ m)
    (hc : forcingCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) ≤ C / (4*((2*(d:ℝ))^2)))
    (hz : responseCost N ((2*(d:ℝ))^2) ((h:ℝ)^beta) m 0 (h/8) ≤ δ)
    (hC : 1 ≤ C) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2)
    (hsmall : 2 * δ * C * (1 + 2 * C) ≤ 1 / 2)
    (hsmall' : 12*C^2*Real.sqrt δ ≤ 1) (hη : 144*(Fintype.card P : ℝ)*C^4*δ < 1)
    (hE : ∀ i ∈ E, i ∉ G ∧ i ∉ F) (hJ : J ⊆ G)
    (hr : ∀ i j, r i ≤ r j + boxDistance P i j) (hg : ∀ y ∈ G, r y = 0)
    (hrpos : ∀ i ∈ E, 1 ≤ r i) (hh : 1 ≤ h)
    (ρ k : ℕ) (hρ : 4 ≤ ρ) (hρ' : Real.exp (3 / 2) ≤ (ρ : ℝ))
    (hk : k ≤ ρ ^ 16) (hG : J.card ≤ k)
    (hlarge : 44 * Real.log (ρ : ℝ) + 2 ≤ ρ)
    (hgap : k * (Real.sqrt δ + 2 * δ * C) < 1 / (4 * C))
    (hwidth : 10*h*ρ^43 ≤ ρ^44) (hball : ∀ x : P, (boxBall x (2*h)).card ≤ ρ)
    (fixed : P → Bool) (hfixed : ∀ i ∉ E, bitActivation (fixed i) = binaryActivation O i)
    (q : unitInterval) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
    (hqρ : 1 + 2 * Real.sqrt (((q : ℝ) * (1 - (q : ℝ)))⁻¹) ≤ (ρ : ℝ)) :
    let B := starIncidence P shape
    let R := B.submatrix id (fun i : J => i.val)
    let count := restoredBitCount B R t ∘ fixedOutside E fixed
    let old := Finset.univ \ E
    let seen := old ∪ radialStrip E r 1 (ρ^59)
    (product (fun _ : P => bernoulli q q.2.1 q.2.2)).prob
      (fun sample => count (fillFree seen sample true) ≠ count (fillFree seen sample false)) ≤
        Real.exp (-3 * ((ρ ^ 15 : ℕ) : ℝ)) := by
  have hactive : E.filter (fun i => 1 ≤ r i) = E := Finset.filter_eq_self.mpr hrpos
  simpa only [hactive] using prob_radial_prescribed_interior_count_dependence_le
    hgood hs diam ho hd ht ht₁ htrans hm hc hz hC hδ hδ₁ hsmall hsmall' hη
    hE hJ hr hg 1 (by omega) hh ρ k hρ hρ' hk hG hlarge hgap hwidth hball
    fixed hfixed q hq₀ hq₁ hqρ

end QuantumPercolation
