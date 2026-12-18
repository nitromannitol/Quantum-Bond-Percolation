import QuantumPercolation.SchurStop
import QuantumPercolation.Finite.CountRange
import QuantumPercolation.Finite.BackgroundCube

/-! Linear interpolation between the two extreme marked and tail assignments. -/

namespace QuantumPercolation
open Matrix Finite
variable {e ι : Type} [Fintype e] [Fintype ι] [DecidableEq e] [DecidableEq ι]
  {M T : Finset ι} {a : ι → ℝ}

def activationPath (a : ι → ℝ) (M T : Finset ι) (s : ℝ) :=
  a + s • signedActivation M T

omit [Fintype ι] in
theorem activationPath_outside (s : ℝ) {i : ι} (hm : i ∉ M) (ht : i ∉ T) :
    activationPath a M T s i = a i := by simp [activationPath,signedActivation,hm,ht]

omit [Fintype ι] in
theorem activationPath_mem (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i ∈ M, a i = 0) (ht : ∀ i ∈ T, a i = 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    activationPath a M T s i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hi : i ∈ M
  · have hn : i ∉ T := fun h => zero_ne_one ((hm i hi).symm.trans (ht i h))
    simpa [activationPath,signedActivation,hi,hn,hm i hi] using hs
  by_cases hj : i ∈ T
  · simp only [activationPath,signedActivation,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      if_neg hi,if_pos hj,ht i hj,Set.mem_Icc]
    constructor <;> linarith [hs.1,hs.2]
  rw [activationPath_outside _ hi hj]
  exact ha i

omit [Fintype e] [DecidableEq e] in
theorem evenSquare_path (B : Matrix e ι ℝ) (s : ℝ) :
    evenSquare B (activationPath a M T s) =
      evenSquare B a + s • evenSquare B (signedActivation M T) := by
  rw [activationPath,evenSquare_add,evenSquare_smul]

end QuantumPercolation
