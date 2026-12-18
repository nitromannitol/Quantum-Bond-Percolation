import QuantumPercolation.EdgeBasis

/-! Theorem 1.1 on a common event, including every component. -/
namespace QuantumPercolation
open LatticeProb Set Module.End Filter MeasureTheory
variable {d L : ℕ} {p : unitInterval} {ω : Config d}

theorem EdgeEvent.localized (h : EdgeEvent p L ω) (X : Calculus)
    (hd : 2 ≤ d) (hL : 1 ≤ L) (hm : 0 < edgeRate d p) :
    Localized (latticeResolution X ω) id (edgeWidth d L) (edgeRate d p / 128) := by
  apply localized_of_envelope Function.injective_id (by positivity) (edgeRadius p L ω)
    (h.envelope X) (fun _ hE => h.compact_density X hd hL hE)
  intro E hE ht
  refine ⟨h.finite_multiplicity X hd hL hE ht,fun u hu => ?_⟩
  exact h.generalized_decay hd hL hm hE ht (eigen_pointwise.mp hu) (waves_polynomial u)

theorem EdgeEvent.component (h : EdgeEvent p L ω) (X : Calculus)
    (hd : 2 ≤ d) (hL : 1 ≤ L) (hm : 0 < edgeRate d p) (a : Site d) :
    Localized (componentResolution ω a X) Subtype.val (edgeWidth d L) (edgeRate d p / 128) := by
  classical
  have hl := h.localized X hd hL hm
  apply localized_of_envelope Subtype.val_injective (by positivity) (fun x => edgeRadius p L ω x.val)
  · intro x y
    rw [component_envelope]
    exact h.envelope X _ _
  · intro E hE ha
    exact component_compact_density ω a X (hl.compact E hE ha)
  · intro E hE ht
    obtain ⟨hf,hdec⟩ := hl.transcendental E hE ht
    exact ⟨component_finite ω a hf,component_decay ω a hdec⟩

theorem lattice_localization (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1) :
    ∃ n : ℕ, let L := 2^n
             0 < edgeWidth d L ∧ 0 < edgeRate d p / 128 ∧
             uniformMoment (bondLaw d p) (edgeRadius p L) (1/4) ∧
             ∀ᵐ ω ∂bondLaw d p, EdgeEvent p L ω ∧ ∀ X : Calculus,
               Localized (latticeResolution X ω) id (edgeWidth d L) (edgeRate d p / 128) ∧
               ∀ a, Localized (componentResolution ω a X) Subtype.val (edgeWidth d L)
                 (edgeRate d p / 128) := by
  have hm := edgeRate_pos (by omega : 0 < d) hp hp'
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨n,hr,ha⟩ := (ht.eventually (eventually_edge_event hd hp hp')).exists
  have hL : 1 ≤ (2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
  refine ⟨n,(edge_bounds hd hL).1,by positivity,hr,?_⟩
  filter_upwards [ha] with ω hω
  exact ⟨hω,fun X => ⟨hω.localized X hd hL hm,hω.component X hd hL hm⟩⟩

end QuantumPercolation
