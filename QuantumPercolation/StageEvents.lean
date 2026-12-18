import QuantumPercolation.ReadyParent

/-! Events over the original independent shape and activation variables. -/

namespace QuantumPercolation
open LatticeProb Finite
noncomputable section
variable {d : ℕ}

abbrev CellSample (d : ℕ) := CellIndex d → Bool × Star d

def stageFailed (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n s : ℕ) (c : Site d) :
    Set (CellSample d) :=
  {w | failedActivationTest (fun i => (w i).2) (L n) z (m n)
    (activationFrozenStage L m z (fun i => (w i).2) (fun i => (w i).1) n)
    (fun i => (w i).1) (s,c)}

def notReady (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n s : ℕ) (c : Site d) :
    Set (CellSample d) :=
  {w | (L n ^ (d+1))^16 <
    (activationBadSites L m z (fun i => (w i).2) (fun i => (w i).1) n ∩
      parentPlusBox c s (L (n+1))).encard}

def countFailure (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n s : ℕ) (c : Site d) (t : ℝ) :
    Set (CellSample d) :=
  {w | let b := fun i => (w i).2
       let a := fun i => (w i).1
       let C := cellBox c s
       let F := activationFrozenStage L m z b a n
       let G := exceptionalSites C (activationBadSites L m z b a n)
       w ∉ notReady L m z n s c ∧ G.Nonempty ∧
         ¬ countsMatch C (fun i => b ((cellEquiv d).symm i))
           (parentIntermediateFrozen F G (L n^(d+1))) a t}

def StageBound (d : ℕ) (p : unitInterval) (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ) : Prop :=
  ∀ s ∈ Finset.Icc (L n) (100*L n), ∀ c : Site d,
    (cellActivationLaw d p).real (stageFailed L m z n s c) ≤ scaleError d (L n)

end
end QuantumPercolation
