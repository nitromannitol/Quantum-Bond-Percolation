import QuantumPercolation.Probability.ConditionalWords
import QuantumPercolation.Probability.ConditionalExposure
import Mathlib.Algebra.BigOperators.Fin

/-! Identify sequential words with the product on any finite ordered strip. -/

namespace QuantumPercolation.FiniteLaw

/-- Read a word in the original exposure order. -/
def wordEquivFin (γ : Type*) : ∀ n, Word γ n ≃ (Fin n → γ)
  | 0 =>
      { toFun := fun _ i => i.elim0
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => by funext i; exact i.elim0 }
  | n + 1 =>
      { toFun := fun w => Fin.snoc (wordEquivFin γ n w.1) w.2
        invFun := fun f => ((wordEquivFin γ n).symm (Fin.init f), f (Fin.last n))
        left_inv := by
          rintro ⟨w, b⟩
          simp only [Fin.init_snoc, Fin.snoc_last, Equiv.symm_apply_apply]
        right_inv := by
          intro f
          simp only [Equiv.apply_symm_apply, Fin.snoc_init_self] }

theorem wordLaw_mass_eq_prod {γ : Type*} [Fintype γ] (P : FiniteLaw γ) :
    ∀ n (w : Word γ n), (wordLaw P n).mass w = ∏ i, P.mass (wordEquivFin γ n w i)
  | 0, _ => by simp [wordLaw]
  | n + 1, w => by
    change (wordLaw P n).mass w.1 * P.mass w.2 =
      ∏ i, P.mass (@Fin.snoc n (fun _ => γ) (wordEquivFin γ n w.1) w.2 i)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, wordLaw_mass_eq_prod P n]

/-- A deterministic enumeration of the sites of a strip converts the fresh
bit word into the independent product law on the actual sites. -/
theorem wordLaw_map_sites {γ ι : Type*} [Fintype γ] [Fintype ι] [DecidableEq ι]
    (P : FiniteLaw γ) (n : ℕ) (order : Fin n ≃ ι) :
    (wordLaw P n).map (fun w i => wordEquivFin γ n w (order.symm i)) =
      product (fun _ : ι => P) := by
  let e : Word γ n ≃ (ι → γ) :=
    (wordEquivFin γ n).trans (Equiv.arrowCongr order (Equiv.refl γ))
  apply FiniteLaw.ext
  intro a
  change ((wordLaw P n).map e).mass a = _
  rw [mass_map_equiv, wordLaw_mass_eq_prod]
  change (∏ i, P.mass (wordEquivFin γ n ((wordEquivFin γ n).symm (a ∘ order)) i)) =
    ∏ i, P.mass (a i)
  simp only [Equiv.apply_symm_apply, Function.comp_apply]
  exact Equiv.prod_comp order (fun i => P.mass (a i))

end QuantumPercolation.FiniteLaw
