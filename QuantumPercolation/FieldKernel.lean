import QuantumPercolation.FieldEquation

/-! Invertibility on the whole background cube from the free-site inequality. -/

namespace QuantumPercolation
open Matrix
open scoped Matrix
variable {e ι : Type*} [Fintype e] [Fintype ι] [DecidableEq e] [DecidableEq ι]
  {B : Matrix e ι ℝ} {t A Γ δ : ℝ} {E F : Finset ι}
  {Q W : ι → Finset ι} {a a₀ : ι → ℝ}

theorem free_field_zero (hl : FreeSiteBound (Finite.gram B) t A Γ δ E F Q W a)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hE : ∀ i ∉ F, a i ≠ 0 → i ∈ E)
    (hδ : 0 ≤ δ) (hsmall : δ < 1)
    {v : e → ℝ} (hv : background B t a *ᵥ v = 0) :
    ∀ i ∈ E, (B.transpose *ᵥ v) i = 0 := by
  let w := B.transpose *ᵥ v
  have he : fieldResidual (Finite.gram B) t a w = 0 := by
    unfold w
    rw [fieldResidual_transpose,hv,mulVec_zero]
  have hc : fieldMax E w ≤ δ * fieldMax E w := by
    apply fieldMax_le (mul_nonneg hδ (fieldMax_nonneg _ _))
    intro x hx
    exact exterior_field hl ha hδ hx (fun i _ => hE i) (fun i _ => congrFun he i)
  have hn : fieldMax E w ≤ 0 := by
    by_contra! h
    exact hc.not_gt (mul_lt_of_lt_one_left h hsmall)
  intro i hi
  exact abs_nonpos_iff.mp ((le_fieldMax w hi).trans hn)

theorem background_unit (hl : FreeSiteBound (Finite.gram B) t A Γ δ E F Q W a)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hE : ∀ i ∉ F, a i ≠ 0 → i ∈ E)
    (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hag : ∀ i ∉ E, a i = a₀ i) (h₀ : IsUnit (background B t a₀)) :
    IsUnit (background B t a) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (background B t a).toLin'
  rw [← LinearMap.ker_eq_bot, Matrix.ker_toLin'_eq_bot_iff]
  intro v hv
  have hz := free_field_zero hl ha hE hδ hsmall hv
  have he : diagonal a *ᵥ (B.transpose *ᵥ v) = diagonal a₀ *ᵥ (B.transpose *ᵥ v) := by
    funext i
    rw [mulVec_diagonal,mulVec_diagonal]
    by_cases hi : i ∈ E
    · simp [hz i hi]
    · rw [hag i hi]
  apply Matrix.mulVec_injective_of_isUnit h₀
  rw [mulVec_zero]
  simp only [background, sub_mulVec, Finite.evenSquare, ← mulVec_mulVec, he] at hv ⊢
  exact hv

end QuantumPercolation
