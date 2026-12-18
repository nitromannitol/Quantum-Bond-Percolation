import QuantumPercolation.ParentCut
import QuantumPercolation.InnerRegion

/-! The cut conditions follow from the component diameter, range and relative margin. -/

namespace QuantumPercolation
open Matrix Finite
variable {ι κ : Type} [Fintype κ] [DecidableEq κ]
  {K : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {O A F : Set ι} {a : ι → ℝ}
  {d : ι → ι → ℕ} {Γ t b m : ℝ} {h D : ℕ}

theorem make_parent_cut (emb : κ ↪ ι) (x : κ)
    (sym : ∀ i j, d i j = d j i) (tri : ∀ i j k, d i k ≤ d i j + d j k)
    (self : ∀ i, d i i = 0) (hs : 8*D+16 ≤ h)
    (diam : ∀ i ∈ F, ∀ j ∈ F, frozenLabel d F i = frozenLabel d F j → d i j ≤ D)
    (margin : ∀ i, 4*d (emb x) i < h → i ∈ Set.range emb)
    (hk : K.IsSymm) (hn : ∀ i j, K i j ≠ 0 → d i j ≤ 1) (hp : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, ∑ j, K.submatrix emb emb i j ≤ Γ)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (ho : ∀ i ∈ O, a i = 1) (hof : O ⊆ F)
    (hinv : IsProjectedInverse (commonSpace (K.submatrix emb emb) (emb ⁻¹' O) (emb ⁻¹' A))
      (t • (1 : Matrix κ κ ℝ) - weightedGram (K.submatrix emb emb)
        (cutActivation (emb ⁻¹' innerRegion d F h (emb x)) (emb ⁻¹' F) (a ∘ emb))) R)
    (hbound : ∀ i j, |R i j| ≤ Real.exp (b - m*d (emb i) (emb j))) :
    ParentCut d K R (innerRegion d F h (emb x)) F O A a emb x Γ t b m (h/8) := by
  let S := innerRegion d F h (emb x)
  have he (i j) (hi : i ∈ O) (hj : j ∈ O) (hd : d i j ≤ 2) : i ∈ S ↔ j ∈ S :=
    ⟨fun h => inner_closed h (hof hi) (hof hj) hd,
      fun h => inner_closed h (hof hj) (hof hi) (by rw [sym]; exact hd)⟩
  have hc : emb x ∈ S := Or.inl (by rw [self]; omega)
  refine ⟨?_,fun i hi j hj hh => he i j hi hj ((hn i j hh).trans (by decide)),
    ?_,fun i hi j hh => margin _ (inner_margin tri diam hs hi (hn i j hh)),hk,ho⟩
  · refine ⟨hc,?_,?_,?_,fun i j k => tri _ _ _,self _,fun i j => hn _ _,
      fun i j => hp _ _,hr,fun i => ha _,?_,hinv,hbound⟩
    · intro j hj
      by_contra hne
      have hl := (inner_near tri hc (show emb j ∉ S from hj) (hn _ _ hne)).2
      have hu := hn (emb x) (emb j) hne
      omega
    · intro i hi j hj hne
      exact (inner_near tri (show emb j ∈ S from hj) hi
        (by rw [sym]; exact hn _ _ hne)).1
    · intro i hi j hj hne
      have hl := (inner_near tri (show emb i ∈ S from hi) hj (hn _ _ hne)).2
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
      exact_mod_cast hl
    · intro i hi
      rw [cutActivation,Set.indicator_of_mem (Set.mem_union_right _ (show i ∈ emb ⁻¹' F from hof hi))]
      exact ho _ hi
  · intro i _ j hj k hko hjn hkn
    apply he j k hj hko
    have h₁ := tri j i k
    rw [sym j i] at h₁
    have := hn i j hjn
    have := hn i k hkn
    omega

end QuantumPercolation
