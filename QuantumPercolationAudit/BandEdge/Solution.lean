import QuantumPercolation.LatticeTheorem
import QuantumPercolation.Evolution
import QuantumPercolation.ClusterTheorem
import QuantumPercolation.RankTheorem

/-!
# The proofs checked by the comparator for the band-edge paper

The five theorems listed in `QuantumPercolationAudit/BandEdge/comparator.json` are proved in the
library `QuantumPercolation`, which this file imports: `QuantumPercolation.lattice_localization`
(Theorem 1.1), `QuantumPercolation.dynamical_localization` (Theorem 1.1 with the estimates (1.3)
and (1.4)), `QuantumPercolation.infinite_cluster_localization` (Theorem 1.2),
`QuantumPercolation.lattice_rank` (infinite rank on the full lattice) and
`QuantumPercolation.infinite_cluster_rank` (Theorem 1.2 (ii)). Their statements and every
declaration they use are restated in `QuantumPercolationAudit/BandEdge/Challenge.lean`.
-/
