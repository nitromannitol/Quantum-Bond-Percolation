import QuantumPercolation.FixedBound
import QuantumPercolation.RadialCount

/-! The multiscale proposition and the fixed-energy estimate on the original bonds. -/
namespace QuantumPercolation
open Filter
variable {d : ℕ} {p : unitInterval}

theorem multiscale (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∀ᶠ N : ℕ in atTop, ScaleConclusion d p N := by
  have hm := half_pos (initialRate_bounds (by omega : 0 < d) hp hp').1
  exact stage_induction hd hp hp' (eventually_count_bound hd hp hp' hm)

theorem fixed_energy (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∀ᶠ N : ℕ in atTop, FixedBound d p N (initialRate d p / 2) := by
  filter_upwards [multiscale hd hp hp',eventually_fixed_bound_of_scale hd hp hp'] with N hs hf
  exact hf hs

end QuantumPercolation
