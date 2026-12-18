import QuantumPercolation.Contraction

/-! Maximum principle and decay relative to the exceptional set. -/

namespace QuantumPercolation
open Matrix
open scoped InnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ι → ℕ} {G : Finset ι} {h : ℕ}
  {D : Matrix ι ι ℝ} {U : Submodule ℝ (EuclideanSpace ℝ ι)} {t m : ℝ} {v : ι → ℝ}

theorem contraction_max (hc : LocalContraction d G h D U t m)
    (hu : WithLp.toLp 2 v ∈ Uᗮ) (he : (t • (1 : Matrix ι ι ℝ) - D) *ᵥ v = 0)
    {φ : ι → ℝ} (hl : ∀ i j, φ i - φ j ≤ d i j) :
    fieldMax Finset.univ (weightField m φ v) ≤ fieldMax G (weightField m φ v) := by
  by_contra! hn
  obtain ⟨x,_,hx⟩ := fieldMax_attained ((fieldMax_nonneg _ _).trans_lt hn)
  by_cases hG : x ∈ G
  · exact hn.not_ge (hx.le.trans (le_fieldMax _ hG))
  have hb := hc v hu x hG (fun i _ => congrFun he i) φ hl
  linarith [fieldMax_nonneg G (weightField m φ v)]

theorem contraction_decay (hc : LocalContraction d G h D U t m)
    (hu : WithLp.toLp 2 v ∈ Uᗮ) (he : (t • (1 : Matrix ι ι ℝ) - D) *ᵥ v = 0)
    {φ : ι → ℝ} (hl : ∀ i j, φ i - φ j ≤ d i j) (hg : ∀ i ∈ G, φ i = 0) (x : ι) :
    |v x| ≤ Real.exp (-m * φ x) * fieldMax G v := by
  have hb := (le_fieldMax _ (Finset.mem_univ x)).trans (contraction_max hc hu he hl)
  have hm : fieldMax G (weightField m φ v) ≤ fieldMax G v := by
    apply fieldMax_le (fieldMax_nonneg _ _)
    intro i hi
    simpa [weightField,hg i hi] using le_fieldMax v hi
  rw [neg_mul,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  simpa only [weightField, abs_mul,abs_of_pos (Real.exp_pos _)] using hb.trans hm

theorem contraction_empty (hc : LocalContraction d ∅ h D U t m)
    (hu : WithLp.toLp 2 v ∈ Uᗮ) (he : (t • (1 : Matrix ι ι ℝ) - D) *ᵥ v = 0) :
    v = 0 := by
  funext x
  apply abs_nonpos_iff.mp
  simpa [fieldMax] using contraction_decay hc hu he (φ := fun _ => 0)
    (fun _ _ => by simp) (by simp) x

end QuantumPercolation
