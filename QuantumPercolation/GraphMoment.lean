import QuantumPercolation.DetourMoment
import QuantumPercolation.GraphExponent

/-! The simultaneous comparison uses measurable radii on the whole product space. -/
namespace QuantumPercolation
open MeasureTheory LatticeProb
variable {d : ℕ} {p : unitInterval} {A c C : ℝ}

noncomputable def graphRadius (A : ℝ) (R : Config d → Site d → ℝ) (ω : Config d) (x : Site d) :=
  A * R ω x + detourAllowance A ω x

theorem graph_uniformMoment (hd : 0 < d) (hA : 1 ≤ A) (hc : 0 < c)
    {R : Config d → Site d → ℝ} (hR : uniformMoment (bondLaw d p) R (1/4))
    (hm : DetourMoment p d A c C) :
    uniformMoment (bondLaw d p) (graphRadius A R) (graphMomentRate A c) := by
  obtain ⟨D,hD⟩ := hR
  refine ⟨Real.exp c * (D+C),fun x => ?_⟩
  obtain ⟨hr,hrm,hri,hrb⟩ := hD x
  obtain ⟨hi,hb⟩ := hm x
  have hM := measurable_detourMax A x
  have hA' : 0 < A := by linarith
  have hgr : Measurable (fun ω => graphRadius A R ω x) := by
    have hu := (measurable_of_countable (fun M : ℕ =>
      A * ((M:ℝ)+1) + (((2*M+1)^d:ℕ):ℝ))).comp hM
    exact (measurable_const.mul hrm).add hu
  let g (ω : Config d) := Real.exp (graphMomentRate A c * graphRadius A R ω x ^ stretch d)
  let G (ω : Config d) := Real.exp c * (Real.exp ((1/4:ℝ) * R ω x ^ stretch d) +
    Real.exp (c * detourMax A ω x))
  have hG : Integrable G (bondLaw d p) := (hri.add hi).const_mul _
  have hle (ω) : g ω ≤ G ω := graphExponent_le hd hA hc (hr ω) (detourMax A ω x)
  have hg : Integrable g (bondLaw d p) := by
    refine hG.mono' ?_ (ae_of_all _ fun ω => ?_)
    · apply Measurable.aestronglyMeasurable
      have := (stretch_pos hd).le
      unfold g
      fun_prop
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle ω
  refine ⟨fun ω => ?_,hgr,hg,(integral_mono hg hG hle).trans ?_⟩
  · have := hr ω
    unfold graphRadius detourAllowance
    dsimp only
    positivity
  unfold G
  rw [integral_const_mul,integral_add hri hi]
  exact mul_le_mul_of_nonneg_left (add_le_add hrb hb) (Real.exp_pos _).le

end QuantumPercolation
