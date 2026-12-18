import QuantumPercolation.SpectralResolution

/-! Splitting multipliers between two disjoint bad sets (§3.2). -/

namespace QuantumPercolation

open Set ContinuousLinearMap
open scoped InnerProductSpace

theorem Admissible.cut {I : Set ℝ} {f : ℝ → ℂ} (h : Admissible I f)
    {A : Set ℝ} (ha : MeasurableSet A) :
    Admissible (I ∩ A) (A.indicator f) := by
  refine ⟨h.1.indicator ha, fun t => ?_, fun t ht => ?_⟩
  · by_cases ht : t ∈ A
    · simpa [ht] using h.2.1 t
    · simp [ht]
  · by_cases hta : t ∈ A
    · exact (indicator_of_mem hta f).trans (h.2.2 t (fun hi => ht ⟨hi,hta⟩))
    · exact indicator_of_notMem hta _

theorem Admissible.conjugate {I : Set ℝ} {f : ℝ → ℂ} (h : Admissible I f) :
    Admissible I (fun t => star (f t)) :=
  ⟨continuous_star.measurable.comp h.1, fun t => by simpa using h.2.1 t, fun t ht => by simp [h.2.2 t ht]⟩

namespace Resolution
variable {ι : Type} [DecidableEq ι] {T : Waves ι →L[ℂ] Waves ι} (S : Resolution T)

theorem entry_conjugate (x y : ι) {I : Set ℝ} {f : ℝ → ℂ} (hf : Admissible I f) :
    ‖S.apply f hf.bounded (delta y) x‖ =
      ‖S.apply _ hf.conjugate.bounded (delta x) y‖ := by
  rw [← S.adjoint f hf.bounded, ← inner_delta, ← inner_delta y, adjoint_inner_right]
  exact norm_inner_symm _ _

theorem envelope_symm (I : Set ℝ) (x y : ι) : S.envelope I x y = S.envelope I y x := by
  haveI : Nonempty {f // Admissible I f} := ⟨⟨fun _ => 0, measurable_const, by simp⟩⟩
  have h (a b : ι) : S.envelope I a b ≤ S.envelope I b a := by
    exact ciSup_le fun f => (S.entry_conjugate a b f.property).trans_le
      (S.entry_le_envelope f.property.conjugate b a)
  exact le_antisymm (h x y) (h y x)

theorem two_box_split {I A B : Set ℝ} (ha : MeasurableSet A) (hd : Disjoint A B)
    (x y : ι) {r s : ℝ}
    (hx : ∀ f (hf : Admissible (I \ A) f), ‖S.apply f hf.bounded (delta x) y‖ ≤ r)
    (hy : ∀ f (hf : Admissible (I \ B) f), ‖S.apply f hf.bounded (delta y) x‖ ≤ s) :
    S.envelope I x y ≤ r + s := by
  classical
  haveI : Nonempty {f // Admissible I f} := ⟨⟨fun _ => 0, measurable_const, by simp⟩⟩
  refine ciSup_le ?_
  rintro ⟨f,hf⟩
  have h₁ : Admissible (I \ A) (Aᶜ.indicator f) := hf.cut ha.compl
  have h₂ : Admissible (I \ B) (A.indicator f) := by
    have h := hf.cut ha
    refine ⟨h.1,h.2.1,fun t ht => h.2.2 t ?_⟩
    exact fun h' => ht ⟨h'.1, disjoint_left.mp hd h'.2⟩
  have he : f = fun t => Aᶜ.indicator f t + A.indicator f t := by
    funext t
    by_cases h : t ∈ A <;> simp [h]
  have hsum : BorelBounded (fun t => Aᶜ.indicator f t + A.indicator f t) := he ▸ hf.bounded
  have hop : S.apply f hf.bounded = S.apply _ h₁.bounded + S.apply _ h₂.bounded := by
    rw [← S.add _ _ _ _ hsum]
    exact congrArg (fun g : {g // BorelBounded g} => S.apply _ g.property)
      (show (⟨f,hf.bounded⟩ : {g // BorelBounded g}) = ⟨_,hsum⟩ from Subtype.ext he)
  change ‖S.apply f hf.bounded (delta y) x‖ ≤ _
  rw [hop, _root_.add_apply, lp.coeFn_add, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    ((S.entry_conjugate _ _ h₁).trans_le (hx _ h₁.conjugate)) (hy _ h₂))

end Resolution
end QuantumPercolation
