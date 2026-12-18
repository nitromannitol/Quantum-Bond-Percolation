import QuantumPercolation.Finite.Spectrum

/-! The weighted incidence products on the two parities of a finite box.
The row type retains every even neighbor of the chosen odd columns. -/

namespace QuantumPercolation.Finite

open Matrix LinearMap Module.End

variable {e o : Type*} [Fintype o]

variable [Fintype e] in
/-- The Gram matrix on the odd columns. -/
def gram (B : Matrix e o ℝ) : Matrix o o ℝ := B.transpose * B

variable [DecidableEq o]

variable [Fintype e] in
/-- The odd square for continuous activations. -/
noncomputable def oddSquare (B : Matrix e o ℝ) (a : o → ℝ) : Matrix o o ℝ :=
  diagonal (Real.sqrt ∘ a) * gram B * diagonal (Real.sqrt ∘ a)

/-- The even square, affine in the individual activations. -/
def evenSquare (B : Matrix e o ℝ) (a : o → ℝ) : Matrix e e ℝ :=
  B * diagonal a * B.transpose

variable [Fintype e] in
theorem oddSquare_eq_transpose_mul (B : Matrix e o ℝ) (a : o → ℝ) :
    oddSquare B a =
      (B * diagonal (Real.sqrt ∘ a)).transpose * (B * diagonal (Real.sqrt ∘ a)) := by
  simp [oddSquare, gram, Matrix.transpose_mul, Matrix.mul_assoc]

theorem evenSquare_eq_mul_transpose (B : Matrix e o ℝ) {a : o → ℝ} (ha : ∀ i, 0 ≤ a i) :
    evenSquare B a =
      (B * diagonal (Real.sqrt ∘ a)) * (B * diagonal (Real.sqrt ∘ a)).transpose := by
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _) (diagonal _) B.transpose, diagonal_mul_diagonal]
  have hdiag : (fun i => (Real.sqrt ∘ a) i * (Real.sqrt ∘ a) i) = a :=
    funext fun i => Real.mul_self_sqrt (ha i)
  rw [hdiag]
  simp [evenSquare, Matrix.mul_assoc]

theorem evenSquare_apply (B : Matrix e o ℝ) (a : o → ℝ) (x y : e) :
    evenSquare B a x y = ∑ i, B x i * a i * B y i := by
  rw [evenSquare, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Changing one activation changes the even square by its column outer product. -/
theorem evenSquare_update (B : Matrix e o ℝ) (a : o → ℝ) (i : o) (s : ℝ) :
    evenSquare B (Function.update a i (a i + s)) =
      evenSquare B a + s • vecMulVec (fun x => B x i) (fun x => B x i) := by
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, evenSquare_apply, vecMulVec_apply, smul_eq_mul]
  rw [← Finset.sum_erase_add _ (fun j => B x j * Function.update a i (a i + s) j * B y j)
    (Finset.mem_univ i), ← Finset.sum_erase_add _ (fun j => B x j * a j * B y j)
    (Finset.mem_univ i)]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, B x j * Function.update a i (a i + s) j * B y j =
        ∑ j ∈ Finset.univ.erase i, B x j * a j * B y j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum, Function.update_self]
  ring

variable [Fintype e] [DecidableEq e]

/-- The two squares have equal eigenspace multiplicities at every nonzero energy. -/
theorem finrank_eigenspace_oddSquare_eq_evenSquare (B : Matrix e o ℝ)
    {a : o → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℝ (eigenspace (oddSquare B a).toEuclideanLin t) =
      Module.finrank ℝ (eigenspace (evenSquare B a).toEuclideanLin t) := by
  rw [oddSquare_eq_transpose_mul, evenSquare_eq_mul_transpose B ha]
  let C := B * diagonal (Real.sqrt ∘ a)
  have hC : C.transpose.toEuclideanLin = C.toEuclideanLin.adjoint := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint C
  have hleft : (C.transpose * C).toEuclideanLin =
      C.transpose.toEuclideanLin.comp C.toEuclideanLin :=
    Matrix.toLpLin_mul_same 2 C.transpose C
  have hright : (C * C.transpose).toEuclideanLin =
      C.toEuclideanLin.comp C.transpose.toEuclideanLin :=
    Matrix.toLpLin_mul_same 2 C C.transpose
  change Module.finrank ℝ (eigenspace (C.transpose * C).toEuclideanLin t) =
    Module.finrank ℝ (eigenspace (C * C.transpose).toEuclideanLin t)
  rw [hleft, hright, hC]
  exact finrank_eigenspace_gram_eq C.toEuclideanLin ht

end QuantumPercolation.Finite
