import QuantumPercolation.Probability.ConditionalSchedule

/-! Average the stopping estimate of Section 5.2 over the original strip bits. -/

namespace QuantumPercolation.FiniteLaw

/-- Pairing two independent arrays gives independent pairs at each
coordinate, in the finite point-mass representation. -/
theorem product_zip {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (P : ι → FiniteLaw α) (Q : ι → FiniteLaw β) :
    ((product P).joint (fun _ => product Q)).map (fun z i => (z.1 i, z.2 i)) =
      product (fun i => (P i).joint (fun _ => Q i)) := by
  let e : ((ι → α) × (ι → β)) ≃ (ι → α × β) :=
    { toFun := fun z i => (z.1 i, z.2 i)
      invFun := fun w => (fun i => (w i).1, fun i => (w i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply FiniteLaw.ext
  intro w
  change (((product P).joint (fun _ => product Q)).map e).mass w = _
  rw [mass_map_equiv]
  change (∏ i, (P i).mass (w i).1) * ∏ i, (Q i).mass (w i).2 =
    ∏ i, (P i).mass (w i).1 * (Q i).mass (w i).2
  exact Finset.prod_mul_distrib.symm

/-- The event on a pair of independent samples has probability equal to
the average, over originals, of its probability under the mark law. -/
theorem prob_joint_event {α β : Type*} [Fintype α] [Fintype β]
    (P : FiniteLaw α) (Q : FiniteLaw β) (event : α × β → Prop) :
    (P.joint (fun _ => Q)).prob event = P.expect (fun a => Q.prob (fun b => event (a, b))) := by
  classical
  unfold prob
  exact expect_joint P (fun _ => Q) _

/-- For the stopping estimate of Section 5.2 we may first fix all original bits to estimate nonstopping
and then average over them. This gives the bound for the same paired
word law used in Section 5.4 and Lemma 5.1. -/
theorem prob_markSample_word_le {q θ ε : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (n : ℕ) (bad : Word (Bool × Bool) n → Prop)
    (hbad : ∀ originals : Fin n → Bool,
      (product (fun _ : Fin n => bernoulli θ hθ₀ hθ₁)).prob (fun coins =>
        bad ((wordEquivFin (Bool × Bool) n).symm (fun i => (originals i, coins i)))) ≤ ε) :
    (wordLaw (markSample hq₀ hq₁ hθ₀ hθ₁) n).prob bad ≤ ε := by
  let S := wordLaw (markSample hq₀ hq₁ hθ₀ hθ₁) n
  let e := wordEquivFin (Bool × Bool) n
  let original := product (fun _ : Fin n => bernoulli q hq₀ hq₁)
  let coin := product (fun _ : Fin n => bernoulli θ hθ₀ hθ₁)
  have hm : S.map e = product (fun _ : Fin n => markSample hq₀ hq₁ hθ₀ hθ₁) :=
    wordLaw_map_sites (markSample hq₀ hq₁ hθ₀ hθ₁) n (Equiv.refl _)
  calc
    _ = (S.map e).prob (bad ∘ e.symm) := by
      rw [prob_map, show ((bad ∘ e.symm) ∘ e) = bad from funext fun w => by simp [Function.comp_def]]
    _ = (original.joint (fun _ => coin)).prob (fun z =>
        bad (e.symm (fun i => (z.1 i, z.2 i)))) := by
      rw [hm]
      simp only [markSample]
      rw [← product_zip (fun _ : Fin n => bernoulli q hq₀ hq₁)
        (fun _ => bernoulli θ hθ₀ hθ₁), prob_map]
      rfl
    _ = original.expect (fun a => coin.prob (fun c => bad (e.symm (fun i => (a i, c i))))) :=
      prob_joint_event original coin _
    _ ≤ original.expect (fun _ => ε) := original.expect_mono hbad
    _ = ε := by rw [expect, ← Finset.sum_mul, original.sum_mass, one_mul]

end QuantumPercolation.FiniteLaw
