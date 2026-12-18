import QuantumPercolation.Probability.BernoulliBond
import QuantumPercolation.Probability.ConditionalBlocks
import QuantumPercolation.SpectralPairs

/-! The independent finite records used by the two-box argument of Section 3.1. -/

open MeasureTheory ProbabilityTheory Set Polynomial

namespace QuantumPercolation

/-- The finite box record of all bond stars belonging to its odd sites,
including bonds from those sites to every neighboring even row. -/
def bondBoxRecord {d : ℕ} (Q : Finset (OddSite d)) (ω : Config d) : Q → Star d :=
  Q.restrict (bondStars ω)

theorem measurable_bondBoxRecord {d : ℕ} (Q : Finset (OddSite d)) :
    Measurable (bondBoxRecord Q) :=
  (Finset.measurable_restrict Q).comp (measurable_bondStars d)

/-- Disjoint odd boxes use disjoint unoriented bond coordinates, even
when the sets of even intermediates intersect. -/
theorem indepFun_bondBoxRecord {d : ℕ} (p : unitInterval)
    (Q R : Finset (OddSite d)) (hdisj : Disjoint Q R) :
    IndepFun (bondBoxRecord Q) (bondBoxRecord R) (bondLaw d p) := by
  have h := indepFun_infinitePi_restrict (μ := fun _ : OddSite d => starLaw d p) Q R hdisj
  have hQR := h.map_prod_eq_prod_map_map (Finset.measurable_restrict Q).aemeasurable
    (Finset.measurable_restrict R).aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_bondBoxRecord Q).aemeasurable
    (measurable_bondBoxRecord R).aemeasurable]
  change (bondLaw d p).map ((fun w => (Q.restrict w, R.restrict w)) ∘ bondStars) =
    ((bondLaw d p).map (Q.restrict ∘ bondStars)).prod ((bondLaw d p).map (R.restrict ∘ bondStars))
  rw [← Measure.map_map (by fun_prop) (measurable_bondStars d),
    ← Measure.map_map (Finset.measurable_restrict Q) (measurable_bondStars d),
    ← Measure.map_map (Finset.measurable_restrict R) (measurable_bondStars d),
    bondLaw_map_bondStars]
  exact hQR

/-- The two-box polynomial estimate for the actual independent bond
records. Only the fixed-energy bounds and polynomial degrees are inputs. -/
theorem bondBox_polynomial_pair_bound {d : ℕ} (p : unitInterval)
    (Q R : Finset (OddSite d)) (hdisj : Disjoint Q R)
    (f : (Q → Star d) → ℝ[X]) (g : (R → Star d) → ℝ[X]) {a b ε : ℝ} {n : ℕ}
    (hε : 0 ≤ ε) (hf : ∀ w, (f w).natDegree ≤ n) (hg : ∀ w, (g w).natDegree ≤ n)
    (hQ : ∀ t ∈ Icc a b, (bondLaw d p).real {ω | t ∈ polynomialBad a b (f (bondBoxRecord Q ω))} ≤ ε)
    (hR : ∀ t ∈ Icc a b, (bondLaw d p).real {ω | t ∈ polynomialBad a b (g (bondBoxRecord R ω))} ≤ ε) :
    (bondLaw d p).real {ω | (polynomialBad a b (f (bondBoxRecord Q ω)) ∩
      polynomialBad a b (g (bondBoxRecord R ω))).Nonempty} ≤ 2 * (n + 1 : ℝ) * ε :=
  polynomial_pair_bound (measurable_bondBoxRecord Q) (measurable_bondBoxRecord R)
    (indepFun_bondBoxRecord p Q R hdisj) f g hε hf hg hQ hR

end QuantumPercolation
