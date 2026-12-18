import QuantumPercolation.FieldKernel
import QuantumPercolation.Finite.BackgroundIndex
import QuantumPercolation.Finite.CountRange
import QuantumPercolation.Finite.Persistence

/-! Integer binary background and constant strict inertia throughout
the free cube, under the local free-field bound. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped Matrix Classical

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

omit [Fintype e] [DecidableEq e] in
/-- The even binary activation matrix has integer entries, with every
even row retained. -/
theorem evenSquare_binary_eq_integer_cast (B : Matrix e o ℤ) (O : Set o) :
    let a : o → ℤ := fun i => if i ∈ O then 1 else 0
    (B * diagonal a * B.transpose).map (Int.castRingHom ℝ) =
      evenSquare (B.map (Int.castRingHom ℝ)) (binaryActivation O) := by
  dsimp only
  ext x y
  rw [Matrix.map_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, map_sum, map_mul,
    evenSquare_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ O <;> simp [hi, binaryActivation]

/-- The initial frozen binary background is invertible at each
transcendental test level. -/
theorem background_binary_unit_of_transcendental (B : Matrix e o ℤ) (O : Set o)
    {t : ℝ} (ht : Transcendental ℚ t) :
    IsUnit (background (B.map (Int.castRingHom ℝ)) t (binaryActivation O)) := by
  have hZ : Transcendental ℤ t :=
    ht.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hu := isUnit_shift_of_transcendental
    (B * diagonal (fun i => if i ∈ O then (1 : ℤ) else 0) * B.transpose) hZ
  rw [evenSquare_binary_eq_integer_cast B O] at hu
  exact hu

omit [Fintype e] in
/-- The background is symmetric for arbitrary real activations. -/
theorem background_isHermitian (B : Matrix e o ℝ) (t : ℝ) (a : o → ℝ) :
    (background B t a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [background, evenSquare, Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype e] [DecidableEq e] in
theorem evenSquare_smul (B : Matrix e o ℝ) (s : ℝ) (a : o → ℝ) :
    evenSquare B (s • a) = s • evenSquare B a := by
  simp [evenSquare, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype e] [DecidableEq e] in
theorem evenSquare_sub (B : Matrix e o ℝ) (a a' : o → ℝ) :
    evenSquare B (a - a') = evenSquare B a - evenSquare B a' := by
  ext x y
  simp only [evenSquare_apply, Pi.sub_apply, Matrix.sub_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

omit [Fintype e] in
/-- The background varies affinely along every line segment. -/
theorem background_affine (B : Matrix e o ℝ) (t s : ℝ) (a a' : o → ℝ) :
    background B t (a + s • (a' - a)) =
      background B t a - s • evenSquare B (a' - a) := by
  rw [background, evenSquare_add, evenSquare_smul, ← sub_sub]
  rfl

/-- The reference activation is binary and supported in the frozen or
background free sets.
All continuous completions of its background free cube are invertible
and have its same strict negative index once the local free-field
bound holds throughout that cube. -/
theorem background_cube_unit_and_negativeIndex_eq
    (B : Matrix e o ℝ) {t A Γ δ : ℝ} {E F : Finset o}
    {Q W : o → Finset o} (O : Set o) (hOF : O ⊆ (F : Set o) ∪ (E : Set o))
    (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hbase : IsUnit (background B t (binaryActivation O)))
    (hlocal : ∀ a : o → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ∉ E, a i = binaryActivation O i) →
      FreeSiteBound (gram B) t A Γ δ E F Q W a)
    (a : o → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hag : ∀ i ∉ E, a i = binaryActivation O i) :
    IsUnit (background B t a) ∧
      negativeIndex (background B t a) = negativeIndex (background B t (binaryActivation O)) := by
  let a₀ := binaryActivation O
  have hbase' : ∀ i, a₀ i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    by_cases hi : i ∈ O <;> simp [a₀, binaryActivation, hi]
  have hunit (b : o → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
      (hbg : ∀ i ∉ E, b i = a₀ i) : IsUnit (background B t b) := by
    apply background_unit (hlocal b hb hbg) hb _ hδ hsmall hbg hbase
    intro i hi hne
    by_contra hn
    apply hne
    rw [hbg i hn]
    have hnot : i ∉ O := fun h => hn ((hOF h).resolve_left hi)
    simp [a₀, binaryActivation, hnot]
  have hseg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∀ i, (a₀ + s • (a - a₀)) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have he : (a₀ + s • (a - a₀)) i = (1 - s) * a₀ i + s * a i := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [he]
    exact convex_Icc (0 : ℝ) 1 (hbase' i) (ha i) (by linarith [hs.2]) hs.1 (by ring)
  refine ⟨hunit a ha hag, ?_⟩
  have hidx := negativeIndex_affine_eq_endpoints (background B t a₀) (evenSquare B (a-a₀))
    (fun s hs => by
      rw [← background_affine]
      apply hunit _ (hseg s hs)
      intro i hi
      simp [hag i hi, a₀])
    (fun s _ => by rw [← background_affine]; exact background_isHermitian B t _)
  have hstep : background B t a₀ - evenSquare B (a - a₀) = background B t a := by
    simpa using (background_affine B t 1 a₀ a).symm
  rw [hstep] at hidx
  exact hidx.symm

end QuantumPercolation.Finite
