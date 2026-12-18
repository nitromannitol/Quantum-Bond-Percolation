import Mathlib
import QuantumPercolationAudit.Vocabulary.Cells
import QuantumPercolationAudit.Vocabulary.Component
import QuantumPercolationAudit.Vocabulary.SpectralResolution

/- Copied verbatim from `QuantumPercolation/Statements.lean` for the comparator:
the declarations that the restated main theorems use, directly or through the definitions
and proofs they contain. Other declarations of that file are omitted. -/

namespace QuantumPercolation
open LatticeProb Set MeasureTheory
noncomputable section
variable {d : ℕ}

def gammaTop (d : ℕ) : ℝ := (2 * (d : ℝ)) ^ 2
def edgeWidth (d L : ℕ) : ℝ := 2 * d - Real.sqrt (gammaTop d - ((L : ℝ) ^ 5)⁻¹)
def squaredWindow (d L : ℕ) : Set ℝ := Icc (gammaTop d - ((L : ℝ) ^ 5)⁻¹) (gammaTop d)
def stretch (d : ℕ) : ℝ := 1 / (20 * d)

def LatticeDecay {ι : Type} (site : ι → Site d) (γ : ℝ) (u : Waves ι) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, ‖u x‖ ≤ C * Real.exp (-γ * latticeDist (site x) 0)

def GraphDecay (ω : Config d) (s : Set (Site d)) (μ : ℝ) (u : Waves s) : Prop :=
  ∃ a : s, ∃ C : ℝ, 0 < C ∧ ∀ x : s, ‖u x‖ ≤ C * Real.exp (-μ * chemicalDist ω x a)

def uniformMoment (P : Measure (Config d)) (R : Config d → Site d → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : Site d, (∀ ω, 0 ≤ R ω x) ∧ Measurable (fun ω => R ω x) ∧
    Integrable (fun ω => Real.exp (c * R ω x ^ stretch d)) P ∧
    (∫ ω, Real.exp (c * R ω x ^ stretch d) ∂P) ≤ C

end
end QuantumPercolation
