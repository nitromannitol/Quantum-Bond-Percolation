import QuantumPercolationAudit.Vocabulary.ClusterTheorem
import QuantumPercolationAudit.Vocabulary.EdgeEvent
import QuantumPercolationAudit.Vocabulary.ProjectionRank
import QuantumPercolationAudit.Vocabulary.RankTheorem

/-!
# The main theorems of the band-edge paper, restated for the comparator

This file and the files it imports, under `QuantumPercolationAudit/Vocabulary/`, depend only on
Mathlib. They copy, verbatim and file by file, every declaration of the library
`QuantumPercolation` (and of the module `LatticeProb.Site` of its dependency
Lattice-Probability) that the statements below use, directly or through the definitions and
proofs they contain. The statements are copied from `QuantumPercolation/LatticeTheorem.lean`,
`QuantumPercolation/Evolution.lean`, `QuantumPercolation/ClusterTheorem.lean` and
`QuantumPercolation/RankTheorem.lean`, with `sorry` in place of the proofs.

The comparator (https://github.com/leanprover/comparator) checks that every declaration used in
these statements is identical here and in the library, that the library proves all five
statements with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and that the
Lean kernel and the independent nanoda kernel accept the proofs.

The spectral statements hold for every `X : Calculus`, the interface of the spectral theorem.
Theorem 1.2 takes the uniqueness of the infinite cluster (`UniquenessInput`) and the
chemical-distance bound of Antal and Pisztora (`ChemicalInput`) as hypotheses (see the README).
-/

namespace QuantumPercolation

section
open LatticeProb Set Module.End Filter MeasureTheory
variable {d L : ℕ} {p : unitInterval} {ω : Config d}

/-- **Theorem 1.1.** For `d ≥ 2` and `0 < p < 1` there is a dyadic scale `L = 2^n` such that,
with `ε = edgeWidth d L` and `γ = edgeRate d p / 128`, almost surely the spectral subspace of
`[0, ε]` has an orthonormal basis of eigenfunctions decaying at rate `γ` in lattice distance,
both for the operator on `ℤᵈ` and for its restriction to every open cluster (`Localized`).
`EdgeEvent` contains the bound `(1.3)` on `f(H)(x, y)` with random radii, and `uniformMoment`
is the moment bound `(1.4)` on these radii. -/
theorem lattice_localization (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∃ n : ℕ, let L := 2^n
             0 < edgeWidth d L ∧ 0 < edgeRate d p / 128 ∧
             uniformMoment (bondLaw d p) (edgeRadius p L) (1/4) ∧
             ∀ᵐ ω ∂bondLaw d p, EdgeEvent p L ω ∧ ∀ X : Calculus,
               Localized (latticeResolution X ω) id (edgeWidth d L) (edgeRate d p / 128) ∧
               ∀ a, Localized (componentResolution ω a X) Subtype.val (edgeWidth d L)
                 (edgeRate d p / 128) :=
  sorry

end

section
open LatticeProb MeasureTheory Set
variable {d L : ℕ} {p : unitInterval} {ω : Config d}

/-- **Theorem 1.1 with the estimates `(1.3)` and `(1.4)`.** The conclusion of Theorem 1.1, the
infinite rank of the spectral projection of `[0, ε]` on `ℤᵈ`, and the bound on the expectation
of `sup_f |f(H)(x, y)|` by `K exp(-k |x - y|^ν)` with `ν = 1/(20d)`. -/
theorem dynamical_localization (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∃ n : ℕ, let L := 2^n
             let ε := edgeWidth d L
             let γ := edgeRate d p / 128
             let I := Icc 0 ε
             0 < ε ∧ 0 < γ ∧ uniformMoment (bondLaw d p) (edgeRadius p L) (1/4) ∧
             (∀ᵐ ω ∂bondLaw d p, EdgeEvent p L ω ∧ ∀ X : Calculus,
               Localized (latticeResolution X ω) id ε γ ∧ InfiniteEdgeRank (latticeResolution X ω) ∧
               ∀ a, Localized (componentResolution ω a X) Subtype.val ε γ) ∧
             ∀ X : Calculus,
               ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ x y : Site d,
                 Integrable (fun ω => (latticeResolution X ω).envelope I x y) (bondLaw d p) ∧
                 (∫ ω, (latticeResolution X ω).envelope I x y ∂bondLaw d p) ≤
                   K * Real.exp (-k * (latticeDist x y : ℝ)^stretch d) :=
  sorry

end

section
open Filter Set Module.End LatticeProb MeasureTheory Function
variable {d L : ℕ} {p : unitInterval} {ω : Config d} {A : ℝ}

/-- **Theorem 1.2.** For `d ≥ 2` and `p_c(d) < p < 1`, assuming uniqueness of the infinite
cluster and the chemical-distance bound, with the scale and rate of Theorem 1.1: almost surely
the infinite cluster is unique, graph distance is comparable to lattice distance up to random
radii (`PathComparison`), every infinite cluster has the rank property (ii) (`ComponentRank`),
and on every cluster the basis decays at rate `γ / A` in graph distance (`GraphLocalized`),
with the corresponding bound on `f(H)(x, y)`. -/
theorem infinite_cluster_localization (hd : 2 ≤ d) (hp : criticalProbability d < p)
    (hp' : (p:ℝ) < 1) (hu : UniquenessInput d p) (hx : ChemicalInput d p) :
    ∃ (n : ℕ) (a₀ k : ℝ), let L := 2^n
                         let A := a₀*d
                         let γ := edgeRate d p/128
                         1 ≤ a₀ ∧ 0 < k ∧ 0 < edgeWidth d L ∧ 0 < γ ∧ 0 < γ/A ∧
                         uniformMoment (bondLaw d p) (edgeRadius p L) (1/4) ∧
                         uniformMoment (bondLaw d p) (graphRadius A (edgeRadius p L)) k ∧
                         ∀ᵐ ω ∂bondLaw d p, UniqueInfinite ω ∧ PathComparison A ω ∧
                           (∀ a, (cluster ω a).Infinite → ComponentRank ω a) ∧
                           EdgeEvent p L ω ∧ ∀ X : Calculus,
                             Localized (latticeResolution X ω) id (edgeWidth d L) γ ∧
                             ∀ a, Localized (componentResolution ω a X) Subtype.val (edgeWidth d L) γ ∧
                               GraphLocalized ω a X (edgeWidth d L) γ (γ/A) ∧
                               ∀ x y : cluster ω a,
                                 (componentResolution ω a X).envelope (Icc 0 (edgeWidth d L)) x y ≤
                                   Real.exp (γ/A * (graphRadius A (edgeRadius p L) ω x -
                                     chemicalDist ω x y)) :=
  sorry

end

section
open Filter Set Module.End LatticeProb MeasureTheory
open scoped Topology
variable {d : ℕ} {p : unitInterval}

/-- **Infinite rank on `ℤᵈ`** (Section 1.2). For `0 < p < 1`, almost surely the spectral
projection of every interval `[0, η]` has infinite rank, and arbitrarily close to zero there
are algebraic eigenvalues of infinite multiplicity with eigenfunctions that do not decay
exponentially. -/
theorem lattice_rank (hd : 0 < d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∀ᵐ ω ∂bondLaw d p, (∀ X : Calculus, InfiniteEdgeRank (latticeResolution X ω)) ∧
      ∀ η : ℝ, 0 < η → ∃ E ∈ Ioc 0 η, IsAlgebraic ℚ E ∧
        Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace (H ω).toLinearMap (E:ℂ)) ∧
        ∃ w : Waves (Site d), H ω w = (E:ℂ) • w ∧ w ≠ 0 ∧
          ∀ γ : ℝ, 0 < γ → ¬ LatticeDecay id γ w :=
  sorry

/-- **Theorem 1.2 (ii).** For `d ≥ 2` and `p_c(d) < p < 1`, assuming uniqueness of the
infinite cluster, almost surely the infinite cluster is unique and has the rank property
`ComponentRank`. -/
theorem infinite_cluster_rank (hd : 2 ≤ d) (hp : criticalProbability d < p)
    (hp' : (p:ℝ) < 1) (hu : UniquenessInput d p) :
    ∀ᵐ ω ∂bondLaw d p, UniqueInfinite ω ∧
      ∀ a : Site d, (cluster ω a).Infinite → ComponentRank ω a :=
  sorry

end

end QuantumPercolation
