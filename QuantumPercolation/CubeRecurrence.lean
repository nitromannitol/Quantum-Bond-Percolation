import QuantumPercolation.Critical
import QuantumPercolation.Finite.CubeReroute
import QuantumPercolation.Finite.CubeTranslate
import QuantumPercolation.Probability.PatternRecurrence

/-! Recurrence of the actual prescribed patterns, including attachment to infinity. -/
namespace QuantumPercolation
open MeasureTheory LatticeProb Finite Set
variable {d : ℕ} {p : unitInterval}

theorem ae_prescribed_occurrences (hd : 0 < d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (A : Finset (Bond d)) (f : Config d → Config d)
    (ho : ∀ ω, ∀ b ∉ A, f ω b = ω b) (hi : ∀ ω ω', ∀ b ∈ A, f ω b = f ω' b)
    (E : Set (Config d)) (hm : MeasurableSet E) (he : 0 < bondLaw d p E) :
    ∀ᵐ ω ∂bondLaw d p, {a : Site d | translateConfig a ω ∈ f '' E}.Infinite := by
  let v : A → Bool := fun b => f (fun _ => false) b.val
  have hf : f = overwritePattern A v := by
    funext ω b
    by_cases hb : b ∈ A
    · rw [overwritePattern,dif_pos hb]
      exact hi ω _ b hb
    rw [overwritePattern,dif_neg hb,ho ω b hb]
  rw [hf]
  exact ae_infinite_translate_occurrences hd p _ (measurableSet_overwritePattern_image A v E hm)
    (ENNReal.toReal_pos (bondLaw_overwrite_image_pos p hp hp' A v E hm he).ne'
      (measure_ne_top _ _))

theorem translate_reads (a : Site d) (ω : Config d) (x : Site d) (i : Fin d) :
    translateConfig a ω (x,i) = ω (x+a,i) := by
  change ω (a+x,i) = _
  rw [add_comm]

theorem ae_isolated_cubes (hd : 0 < d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∀ᵐ ω ∂bondLaw d p, ∀ n : ℕ, {c : Site d | IsolatedCubePattern ω c n}.Infinite := by
  apply ae_all_iff.mpr
  intro n
  have h := ae_prescribed_occurrences hd hp hp'
    (cubeIncidentBonds (cubeEmbedding 0 : CubeIndex d n ↪ Site d))
    (fun ω => prescribeIsolatedCube ω 0 n)
    (fun ω b hb => prescribeIsolatedCube_eq_outside ω 0 n hb)
    (fun ω ω' b hb => prescribeIsolatedCube_eq_record ω ω' 0 n hb)
    univ MeasurableSet.univ (by simp)
  filter_upwards [h] with ω hω
  apply hω.mono
  rintro a ⟨v,_,he⟩
  have hh := prescribeIsolatedCube_pattern v (0 : Site d) n
  change prescribeIsolatedCube v 0 n = translateConfig a ω at he
  rw [he] at hh
  simpa using hh.of_translated (translate_reads a ω)

theorem ae_attached_pairs (hd : 2 ≤ d) (hp : criticalProbability d < p)
    (hp' : (p:ℝ) < 1) (axis : Fin d) :
    ∀ᵐ ω ∂bondLaw d p, ∀ n : ℕ, ∀ hn : 0 < n,
      {c : Site d | ReflectedCubePattern ω c axis n hn ∧ (cluster ω c).Infinite}.Infinite := by
  apply ae_all_iff.mpr
  intro n
  have h := ae_prescribed_occurrences (by omega : 0 < d) (supercritical_pos hp) hp'
    (largeCubeBonds 0 (n+1)) (fun ω => prescribeReflectedPair ω 0 axis n)
    (fun ω b hb => prescribeReflectedPair_eq_outside ω 0 axis n hb)
    (fun ω ω' b hb => prescribeReflectedPair_eq_record ω ω' 0 axis n hb)
    _ (measurable_infinite_cluster 0) (origin_infinite_pos hp)
  filter_upwards [h] with ω hω
  intro hn
  apply hω.mono
  rintro a ⟨v,hv,he⟩
  have hh := prescribeReflectedPair_pattern v 0 axis n hn
  have hi := prescribeReflectedPair_preserves_infinite hd v 0 axis n hv
  change prescribeReflectedPair v 0 axis n = translateConfig a ω at he
  rw [he] at hh hi
  exact ⟨by simpa using hh.of_translated (translate_reads a ω),
    by simpa using (cluster_infinite_translate_iff a 0 (translate_reads a ω)).mp hi⟩

end QuantumPercolation
