import QuantumPercolation.Calculus
import QuantumPercolation.OddIntertwine

/-! Parity reflection and the spectral pushforward under the squared energy. -/
namespace QuantumPercolation
open LatticeProb
noncomputable section
variable {d : ℕ} (X : Calculus) (ω : Config d)

def latticeResolution := X.resolve (H ω) (H_selfAdjoint ω)
def cellResolution := X.resolve (cellOperator ω) (cellOperator_selfAdjoint ω)

theorem square_H (u : Waves (Site d)) :
    adjacencyOp ω (adjacencyOp ω u) =
      ((1:ℝ):ℂ) • H ω (H ω u) + ((-4*(d:ℝ) : ℝ):ℂ) • H ω u +
        ((gammaTop d : ℝ):ℂ) • u := by
  simp only [H,sub_apply,smul_apply,
    one_apply_eq_self,map_sub,map_smul,gammaTop]
  push_cast
  module

theorem spectral_square (f : ℝ → ℂ) (hf : BorelBounded f)
    (hg : BorelBounded (f ∘ squaredEnergy d)) (u : Waves (Site d)) :
    (cellResolution X ω).apply f hf (collectSites (oddEmbedding d) u) =
      collectSites (oddEmbedding d) ((latticeResolution X ω).apply _ hg u) := by
  have he : spectralQuadratic 1 (-4*d) (gammaTop d) = squaredEnergy d := by
    ext
    unfold spectralQuadratic squaredEnergy gammaTop
    ring
  have hh := X.intertwine (H_selfAdjoint ω) (cellOperator_selfAdjoint ω)
    (collectSites (oddEmbedding d)) 1 (-4*d) (gammaTop d)
    (fun u => by rw [collect_square,square_H]) f hf (by rw [he]; exact hg) u
  simp only [he] at hh
  exact hh

theorem spectral_reflect (f : ℝ → ℂ) (hf : BorelBounded f)
    (hg : BorelBounded (fun t => f (4*d - t))) (u : Waves (Site d)) :
    (latticeResolution X ω).apply f hf (parityUnitary d u) =
      parityUnitary d ((latticeResolution X ω).apply _ hg u) := by
  let J := (parityUnitary d).toContinuousLinearEquiv.toContinuousLinearMap
  have he : f ∘ spectralQuadratic 0 (-1) (4*d) = fun t => f (4*d - t) := by
    funext t
    simp [spectralQuadratic,sub_eq_neg_add]
  have hc (u) : H ω (J u) = J (((0:ℝ):ℂ) • H ω (H ω u) +
      ((-1:ℝ):ℂ) • H ω u + ((4*d : ℝ):ℂ) • u) := by
    have hj (v : Waves (Site d)) : J (J v) = v := lp.ext (parity_parity v)
    apply (parityUnitary d).injective
    change J _ = J _
    rw [hj]
    change parityUnitary d (H ω (parityUnitary d u)) = _
    rw [parityUnitary_H]
    simp [sub_eq_neg_add]
  have hh := X.intertwine (H_selfAdjoint ω) (H_selfAdjoint ω) J 0 (-1) (4*d)
    hc f hf (by rw [he]; exact hg) u
  simp only [he] at hh
  exact hh

end
end QuantumPercolation
