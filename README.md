# Band-edge localization for quantum bond percolation

[![CI](https://github.com/nitromannitol/Quantum-Bond-Percolation/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Quantum-Bond-Percolation/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Quantum-Bond-Percolation/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Quantum-Bond-Percolation/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> [*Band-edge localization for quantum bond percolation*](paper/band-edge-localization.pdf).
> AI-generated manuscript, unpublished.

A quantum particle hops between neighboring sites of the integer lattice, but only along the bonds that survive independent bond percolation.
The paper proves that, in every dimension at least two, the states at the bottom of the energy spectrum are localized: they have an orthonormal basis of exponentially decaying eigenfunctions, on the whole lattice, on every cluster and, in graph distance, on the infinite cluster.
Both main theorems are proved in Lean, with no `sorry` and only the standard axioms.
The spectral theorem for bounded self-adjoint operators is taken as an input rather than constructed, and Theorem 1.2 also assumes two published results on percolation (see [What is assumed](#what-is-assumed)).

## The paper

Fix an integer $d\ge2$ and $0<p<1$.
Open each nearest-neighbor bond $\{x,y\}$ of $\mathbb Z^d$ independently with probability $p$, and write $\omega_{\{x,y\}}\in\{0,1\}$ for its indicator.
The *clusters* are the connected components of the graph of open bonds.
The paper studies the operator

$$(Hu)(x)=2d\,u(x)-\sum_{y\sim x}\omega_{\{x,y\}}\,u(y)\quad\text{on }\ell^2(\mathbb Z^d),$$

the energy of a quantum particle that can hop only along open bonds.
Its diagonal is $2d$ at every site, even at a site with no open bond, so $H$ is bounded, self-adjoint and nonnegative.
Its spectrum is almost surely $[0,4d]$, and $0$ is the bottom edge.
For a cluster $\mathcal C$, $H_{\mathcal C}$ is the restriction of $H$ to $\ell^2(\mathcal C)$, and $P_\eta(T)=\mathbf 1_{[0,\eta]}(T)$ is the spectral projection of an operator $T$ onto energies in $[0,\eta]$.

*Localization* means that a spectral subspace is spanned by eigenfunctions that decay exponentially away from a center.
Above the percolation threshold even the infinite cluster has finitely supported eigenfunctions with energies arbitrarily close to zero.
The question is whether exponentially decaying eigenfunctions span the whole spectral subspace of some interval $[0,\varepsilon]$.

**Theorem 1.1.** There are deterministic $\varepsilon,\gamma>0$ such that almost surely the following holds for $T=H$ and, simultaneously, for $T=H_{\mathcal C}$ on every cluster $\mathcal C$.
The range of $P_\varepsilon(T)$ has an orthonormal basis of eigenfunctions $u$ of $T$ with $|u(x)|\le C_u e^{-\gamma|x|_\infty}$.

The proof bounds every function of the operator.
Almost surely, for every Borel $f$ with $|f|\le\mathbf 1_{[0,\varepsilon]}$ and all sites $x,y$, $|f(T)(x,y)|\le e^{\gamma R_x}e^{-\gamma|x-y|_\infty}$; this is (1.3).
The random radii satisfy $\sup_x\mathbb E\exp(cR_x^\nu)<\infty$ with $\nu=1/(20d)$ and some $c>0$; this is (1.4).
Taking $f(E)=e^{-itE}\mathbf 1_{[0,\varepsilon]}(E)$ bounds the amplitude for travel from $y$ to $x$ uniformly in time.
One may take $\varepsilon=2d-\sqrt{(2d)^2-L^{-5}}$ for a large power of two $L$.

Let $p_c(d)$ be the supremum of the $p$ for which the origin lies in an infinite cluster with probability zero.
For $p>p_c(d)$ there is almost surely exactly one infinite cluster $\mathcal C_\infty$; write $H_\infty=H_{\mathcal C_\infty}$.
The *graph distance* $D_\omega(x,y)$ is the number of bonds in a shortest open path from $x$ to $y$.

**Theorem 1.2.** Let $p_c(d)<p<1$ and let $\varepsilon$ be as in Theorem 1.1.
There is a deterministic $\mu>0$ such that almost surely:

1. the range of $P_\varepsilon(H_\infty)$ has an orthonormal basis of eigenfunctions $u$ of $H_\infty$, each with a center $x_u\in\mathcal C_\infty$ such that $|u(x)|\le C_u e^{-\mu D_\omega(x,x_u)}$;
2. for every $\eta>0$ the projection $P_\eta(H_\infty)$ has infinite rank.

In both theorems the basis can be chosen finitely supported at algebraic energies.
Every transcendental eigenvalue in $[0,\varepsilon]$ has finite multiplicity, and each of its eigenfunctions decays.
The proof is a multiscale analysis: it groups the bonds at each odd site, squares the adjacency operator, and compares eigenvalue counts as the more distant bonds are revealed in layers.

## The main theorems in Lean

| Paper | Lean declaration | File |
| --- | --- | --- |
| Theorem 1.1 | `QuantumPercolation.lattice_localization` | [`LatticeTheorem.lean`](QuantumPercolation/LatticeTheorem.lean) |
| Theorem 1.1 with (1.3), (1.4) and the expected bound on $f(H)(x,y)$ | `QuantumPercolation.dynamical_localization` | [`Evolution.lean`](QuantumPercolation/Evolution.lean) |
| Theorem 1.2 | `QuantumPercolation.infinite_cluster_localization` | [`ClusterTheorem.lean`](QuantumPercolation/ClusterTheorem.lean) |
| Theorem 1.2 (ii) | `QuantumPercolation.infinite_cluster_rank` | [`RankTheorem.lean`](QuantumPercolation/RankTheorem.lean) |
| Infinite rank of $P_\eta(H)$ for every $0<p<1$ (Section 1.2) | `QuantumPercolation.lattice_rank` | [`RankTheorem.lean`](QuantumPercolation/RankTheorem.lean) |

File paths are relative to [`QuantumPercolation/`](QuantumPercolation).

How to read the statements:

| Lean name | Meaning |
| --- | --- |
| `bondLaw d p` | The law of the bonds |
| `ω : Config d` | A bond configuration, recording each bond by its lower endpoint and its direction |
| `H ω` | The operator $H$ |
| `cluster ω a` | The cluster of the site `a` |
| `Calculus` | The spectral theorem in the form used (see [What is assumed](#what-is-assumed)) |
| `latticeResolution X ω` | For `X : Calculus`, the spectral projections and Borel functions of $H$ |
| `componentResolution ω a X` | The same for the restriction of $H$ to `cluster ω a` |
| `Localized` | The conclusion of Theorem 1.1 for one operator, with the statements on algebraic and transcendental energies |
| `edgeWidth d L` | $\varepsilon$, for $L=2^n$ |
| `edgeRate d p / 128` | $\gamma$ |
| `EdgeEvent p L ω` | A property of the configuration that includes the bound (1.3) for $T=H$, with $R_x$ given by `edgeRadius p L ω x` |
| `uniformMoment` | The moment bound (1.4), with $c=1/4$ |
| `criticalProbability d` | $p_c(d)$ |
| `PathComparison A ω` | The graph distance from $x$ to $y$ is at most $A\lVert x-y\rVert_\infty$ plus a random term $B_x$ |
| `GraphLocalized` | Conclusion (i) of Theorem 1.2, with $\mu=\gamma/A$ |
| `ComponentRank` | Contains conclusion (ii) of Theorem 1.2 |

## All numbered results

The paper has six numbered results.
The two theorems are in the table above.
The other four are steps of the multiscale analysis, and they use none of the assumed results.
In Sections 5 and 6, $\rho=h^{d+1}$, where $h$ is the smaller of two consecutive scales.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Proposition 2.1 | `QuantumPercolation.multiscale` | For every large enough initial scale, every admissible sequence of scales and every energy in the window: the rates stay in $[m_*,1)$ for a fixed $m_*>0$, the frozen components at scale $L_j$ have diameter at most $L_j^{4/5}$, and each box of side between $L_j$ and $100L_j$ fails the resolvent bound (2.6) with probability at most $e^{-L_j^\nu}$. |
| Lemma 5.1 | `QuantumPercolation.expect_radial_strip_width_le` | Revealing the free variables on one strip of width $\rho^{44}$ reduces the expected difference between the largest and smallest possible eigenvalue counts by the factor $\rho^{-3}$. |
| Corollary 5.2 | `QuantumPercolation.prob_radial_prescribed_interior_count_dependence_le` | After the free variables at radius in $[b,b+\rho^{59})$ are sampled, the count no longer depends on the remaining variables, except with probability at most $e^{-3\rho^{15}}$. |
| Lemma 6.1 | `QuantumPercolation.eventually_conditional_gap` | Given a history with at most $\rho^{16}$ exceptional sites near the box, the resampled variables violate the gap bound (6.1), or the box test at the next scale, with probability at most $2e^{-3\rho^{15}}$. |

The Lean statements of Lemma 5.1 and Corollary 5.2 carry the standing assumptions of Section 5 as explicit hypotheses.
The declaration for Lemma 6.1 bounds the probability that either (6.1) or the box test at the next scale fails.

## What is assumed

The following published theorems are not proved here.

- **Spectral theorem** (`QuantumPercolation.Calculus`, built on `QuantumPercolation.Resolution`). Every bounded self-adjoint operator on $\ell^2$ of a countable set has a projection-valued spectral measure and a bounded Borel functional calculus, with the usual rules for sums, products, adjoints, norms and eigenvectors. The calculus is compatible with bounded maps $J$ satisfying $BJ=J(aT^2+bT+c)$. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorems 3.1 and 3.7. A `Calculus` packages these rules for all such operators at once. The spectral statements hold for every `X : Calculus`, and the Lean code does not construct one.
- **Uniqueness of the infinite cluster** (`QuantumPercolation.UniquenessInput`). For bond percolation on $\mathbb Z^d$ with parameter $p$, either almost surely every cluster is finite, or almost surely exactly one cluster is infinite. Burton and Keane (1989), in the form of Grimmett, *Uniqueness and multiplicity of infinite clusters*, IMS Lecture Notes–Monograph Series 48 (2006), Theorem 1, p. 26. Theorem 1.2 takes it as a hypothesis.
- **Chemical distance** (`QuantumPercolation.ChemicalInput`). For $p>p_c(d)$ there is $a\ge1$ such that the probability that $0$ and $y$ are connected, but only by open paths with more than $a|y|_1$ bonds, decays exponentially in $|y|_1$. Antal and Pisztora, *Ann. Probab.* 24 (1996), 1036–1048, Theorem 1.1, (1.3), p. 1037. Theorem 1.2 takes it as a hypothesis; conclusion (ii) does not use it.

The match between each Lean statement and its source has not been checked by a human.
The comparator challenge carries the same inputs.

## Scope

- **Bonds.** A configuration records each bond by its lower endpoint and coordinate direction. All sites remain, and the diagonal of $H$ is $2d$ at every site.
- **Distances.** Lattice distance is the $\ell^\infty$ distance (`latticeDist`). Graph distance is the length of a shortest open path (`chemicalDist`).
- **Clusters.** Theorem 1.1 is stated for the cluster of every site. The graph-distance bound of Theorem 1.2 is stated for every cluster, not only the infinite one.
- **Constants.** The scale is $L=2^n$ for some $n$, and the rate in Theorem 1.2 is $\gamma/A$ with $A=a_0d$, where $a_0$ is the constant of the chemical-distance bound.

## Checking the proofs

- **No `sorry`.** The library contains no `sorry`, `admit` or `axiom`, and CI checks this.
- **Standard axioms only.** [`Audit.lean`](Audit.lean) visits all 3256 declarations of the library and checks that each depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **Independent check of the statements.** [`QuantumPercolationAudit/BandEdge/Challenge.lean`](QuantumPercolationAudit/BandEdge/Challenge.lean) restates the five theorems of the first table, with the same hypotheses. It imports only Mathlib and verbatim copies, under [`QuantumPercolationAudit/Vocabulary`](QuantumPercolationAudit/Vocabulary), of every declaration the statements use, including the lattice definitions from Lattice-Probability. The matching [`Solution.lean`](QuantumPercolationAudit/BandEdge/Solution.lean) imports the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that both state the same theorems with the same definitions and that the proofs use only the standard axioms. Both the Lean kernel and the independent nanoda kernel must accept the proofs.
- **Continuous integration.** The **CI** workflow builds the library, checks for `sorry` and runs the axiom audit. The **Comparator** workflow runs the comparator pair. Both run on every push to `main` that changes more than Markdown files.

## Building

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get                   # download the compiled Mathlib
lake build                           # build the library
lake env lean Audit.lean             # axiom audit
lake build QuantumPercolationAudit   # the comparator pair
```

The toolchain is Lean `v4.32.0` ([`lean-toolchain`](lean-toolchain)).
Mathlib is pinned at commit `81a5d257` and [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit `b6177693` in [`lakefile.lean`](lakefile.lean); the library uses only its module `LatticeProb.Site`.
The comparator itself is run as in [`.github/workflows/comparator.yml`](.github/workflows/comparator.yml).

## Repository layout

| Path | Contents |
| --- | --- |
| [`QuantumPercolation`](QuantumPercolation) | The library: the model and spectral interface, the multiscale analysis, the finite-dimensional estimates in `Finite/` and the probability estimates in `Probability/` |
| [`QuantumPercolation.lean`](QuantumPercolation.lean) | Imports the whole library |
| [`Audit.lean`](Audit.lean) | The axiom audit |
| [`QuantumPercolationAudit`](QuantumPercolationAudit) | The comparator pair |
| [`paper`](paper) | The paper as a PDF |
| [`.github/workflows`](.github/workflows) | The CI and Comparator workflows |

## How this was built

The paper is AI-generated.
Ahmed Bou-Rabee and Lingfu Zhang posed the problem together.
GPT-6.3 Astra developed the proofs and revised them with GPT-6.2 Sol, as the note on the first page of the paper and its section on the use of artificial intelligence describe.
The Lean code was written with AI assistance, under the direction of Ahmed Bou-Rabee.
Every proof is checked by the Lean kernel.

## Authors

The Lean development is by **Ahmed Bou-Rabee**.
It is built on [Lean 4](https://lean-lang.org), [Mathlib](https://github.com/leanprover-community/mathlib4) and [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability).

## License

The Lean library, software, documentation and included paper are distributed under the [Apache License 2.0](LICENSE).
Cited third-party works and dependencies retain their own licenses.
