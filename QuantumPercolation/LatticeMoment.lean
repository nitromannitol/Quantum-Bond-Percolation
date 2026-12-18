import QuantumPercolation.RadiusMoment

/-! Uniformity over the entire lattice, with no assumption of independence between neighbors. -/
namespace QuantumPercolation
open MeasureTheory LatticeProb
variable {d : ℕ} {p : unitInterval}

theorem lattice_uniformMoment (hd : 0 < d) (R : CellIndex d → Config d → ℕ)
    (hm : ∀ i, Measurable (R i)) {C : ℝ}
    (hc : ∀ i, Integrable (fun ω => Real.exp ((1/2:ℝ)*(R i ω:ℝ)^stretch d)) (bondLaw d p) ∧
      (∫ ω, Real.exp ((1/2:ℝ)*(R i ω:ℝ)^stretch d) ∂bondLaw d p) ≤ C) :
    uniformMoment (bondLaw d p) (fun ω x => latticeRadius (fun i => R i ω) x) (1/4) := by
  refine ⟨Real.exp 1 * (1 + ((1+2*d:ℕ):ℝ) * |C|),fun x => ?_⟩
  let S := oddNeighbors x
  let f (i) (ω) := Real.exp ((1/2:ℝ)*(R i ω:ℝ)^stretch d)
  let G (ω) := Real.exp 1 * (1 + ∑ i ∈ S, f i ω)
  let r (ω) : ℝ := latticeRadius (fun i => R i ω) x
  let g (ω) := Real.exp ((1/4:ℝ)*r ω^stretch d)
  have hr : Measurable r := by
    have hh := measurable_sup_radius S hm
    exact (measurable_of_countable (fun n : ℕ => ((3+2*n:ℕ):ℝ))).comp hh
  have hf (i) (_ : i ∈ S) : Integrable (f i) (bondLaw d p) := (hc i).1
  have hi : Integrable (fun ω => ∑ i ∈ S, f i ω) (bondLaw d p) := integrable_finsetSum _ hf
  have hG : Integrable G (bondLaw d p) :=
    ((integrable_const (1:ℝ)).add hi).const_mul _
  have hle (ω) : g ω ≤ G ω := radius_exp_le hd S (fun i => R i ω)
  have hg : Integrable g (bondLaw d p) := by
    refine hG.mono' (by apply Measurable.aestronglyMeasurable; unfold g; have := (stretch_pos hd).le; fun_prop) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle ω
  refine ⟨fun ω => Nat.cast_nonneg _,hr,hg,(integral_mono hg hG hle).trans ?_⟩
  unfold G
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_finsetSum S hf,
    integral_const,probReal_univ,one_smul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add_right
  calc
    _ ≤ ∑ _i ∈ S, |C| := Finset.sum_le_sum fun i _ => (hc i).2.trans (le_abs_self _)
    _ = (S.card:ℝ)*|C| := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (oddNeighbors_card x)) (abs_nonneg _)

end QuantumPercolation
