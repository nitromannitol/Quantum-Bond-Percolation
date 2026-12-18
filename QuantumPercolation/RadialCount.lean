import QuantumPercolation.ParentBudget
import QuantumPercolation.ParentColumns
import QuantumPercolation.StageInduction
import QuantumPercolation.Probability.CountingRadialScales
import QuantumPercolation.Probability.CountingRadialTail

/-! Apply the radial estimate to the actual parent with its adaptively exposed history. -/
namespace QuantumPercolation
open Filter LatticeProb Finite
variable {d : ℕ} {p : unitInterval}

def RedrawBound (d : ℕ) (p : unitInterval) (mstar : ℝ) (h : ℕ) : Prop :=
  ∀ (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ), L n = h →
    L (n+1) ≤ 2 * h ^ scalePower d → 2 ≤ z → mstar ≤ m n → m n ≤ 1 →
    (∀ j, 1 ≤ L j) → (∀ j, 2*L j ≤ L (j+1)) →
    (∀ (b : CellIndex d → Star d) a, diameterBound (activationFrozenStage L m z b a n) h) →
    ∀ s ∈ Finset.Icc (L (n+1)) (100*L (n+1)), ∀ c : Site d, ∀ t ∈ testWindow h z,
      Transcendental ℚ t → ∀ w : CellSample d,
        let q := starActivation d p
        let C := cellBox c s
        (FiniteLaw.product (fun _ : oddCellSet C => FiniteLaw.bernoulli q q.2.1 q.2.2)).prob
          (fun v => redrawSample L m z n C w v ∈ countFailure L m z n s c t) ≤
        Real.exp (-(3*((h^(d+1):ℕ):ℝ)^15))

theorem eventually_redraw_bound (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    {mstar : ℝ} (hm : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, RedrawBound d p mstar h := by
  classical
  have hd' : 0 < d := by omega
  let q := starActivation d p
  have hq₀ : 0 < (q:ℝ) := starActivation_pos hd' hp
  have hq₁ : (q:ℝ) < 1 := by
    unfold q
    rw [starActivation_val]
    exact sub_lt_self _ (pow_pos (sub_pos.mpr hp') _)
  filter_upwards [eventually_parent_budget hd' hm,eventually_radial_scales hd q,
    eventually_forcing_cost d (show 0 < (2*(d:ℝ))^2 by positivity),
    eventually_field_cost d ((2*(d:ℝ))^2) hm,eventually_child_margin] with h hb hr hc he hs
  intro L m z n hn hu hz hmin hmax hpos hscale hdiam s hside c t ht htrans
  subst h
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hside
  have hh := hpos n
  have hle := hscale n
  have h₁ : L n ≤ s := by omega
  have h₂ : s ≤ 200 * L n ^ scalePower d := by omega
  intro w
  refine prob_redrawFailure_le L m z n s c t w _ (Real.exp_pos _).le hlo (hpos _) ?_
  intro a C F G ρ E J B R count hG hgc hk seen
  let P := oddCellSet C
  let b := fun i => (w i).2
  let r := fun i : P => parentRadius G hG i.val
  have hj : J ⊆ parentExceptionalColumns C G := Finset.filter_subset _ _
  have hk' : J.card ≤ ρ^16 :=
    (Finset.card_le_card hj).trans ((card_parentExceptionalColumns hgc).le.trans hk)
  have hgood := sampled_goodChildren F hd' hh h₁ c b a z (m n)
  have ho : testOccupied C F a ⊆ (frozenCols C F : Set P) := by
    rw [coe_frozenCols]
    exact fun _ hi => hi.1
  have hE (i) (hi : i ∈ E) : i ∉ parentExceptionalColumns C G ∧ i ∉ frozenCols C F := by
    obtain ⟨hf,hg⟩ := (mem_redrawCols C F G i).mp hi
    refine ⟨mt (mem_parentExceptionalColumns C G i).mp hg,?_⟩
    exact fun h => hf (Finset.mem_filter.mp h).2
  have hzero (i) (hi : i ∈ parentExceptionalColumns C G) : r i = 0 :=
    parentRadius_eq_zero_of_mem hG i.val ((mem_parentExceptionalColumns C G i).mp hi)
  obtain ⟨hA,hδ,hδ',hsm,hgap,hsm',hη⟩ := hb c s (hh.trans h₁) h₂ J.card
    (Finset.card_le_univ J)
  obtain ⟨hρ,hρ',hlarge,hwidth,hball,hq⟩ := hr
  have hprob := prob_radial_fixed_background_count_dependence_le
    (G := parentExceptionalColumns C G) (F := frozenCols C F) (r := r)
    hgood hs (diam_frozenCols C F (hdiam b a)) ho hd' ht
    (one_le_of_mem_testWindow hz ht) htrans (hm.le.trans hmin) hc (he _ hmin hmax)
    hA hδ hδ' hsm hsm' hη hE hj (fun i j => parentRadius_le_add hG i.val j.val)
    hzero (radius_redraw_pos C F G hG) hh ρ J.card hρ hρ' hk' le_rfl
    hlarge hgap hwidth (hball P) (fixedCols C F a) (fun i _ => bit_fixedCols C F a i)
    q hq₀ hq₁ hq
  rw [Nat.cast_pow,neg_mul] at hprob
  exact hprob

theorem eventually_count_bound (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    {mstar : ℝ} (hm : 0 < mstar) :
    ∀ᶠ h : ℕ in atTop, CountBound d p mstar h := by
  filter_upwards [eventually_redraw_bound hd hp hp' hm] with h hb
  intro L m z n hn hu hz hmin hmax hpos hscale hdiam s hside c t ht htrans
  exact countFailure_finite p (by omega) hp L m z n s c t hpos hscale
    (hb L m z n hn hu hz hmin hmax hpos hscale hdiam s hside c t ht htrans)

end QuantumPercolation
