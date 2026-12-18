import QuantumPercolation.Finite.Counts
import QuantumPercolation.Finite.Window

/-! The two strict counts determine the multiplicity in the half-open
window, with matching positive-energy counts on both parities. -/

namespace QuantumPercolation.Finite

open Matrix LinearMap Module.End

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem finrank_spectralSubspace_eq_sum
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) (s : Set ℝ) (levels : Finset ℝ)
    (hlevels : ∀ i, hA.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i ∈ s →
      hA.eigenvalues rfl i ∈ levels)
    (hsubset : ↑levels ⊆ s) :
    Module.finrank ℝ (spectralSubspace A s) =
      ∑ t ∈ levels, Module.finrank ℝ (eigenspace A t) := by
  classical
  let f : Fin (Module.finrank ℝ E) → ℝ := hA.eigenvalues rfl
  let is := Finset.univ.filter (fun i => f i ∈ s)
  have hf : (is : Set (Fin (Module.finrank ℝ E))).MapsTo f levels := by
    intro i hi
    exact hlevels i ((Finset.mem_filter.mp hi).2)
  rw [finrank_spectralSubspace A hA s]
  calc
    _ = is.card := Fintype.card_subtype _
    _ = ∑ t ∈ levels, (is.filter fun i => f i = t).card :=
      Finset.card_eq_sum_card_fiberwise hf
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      have hs : is.filter (fun i => f i = t) = Finset.univ.filter (fun i => f i = t) := by
        ext i
        simp [is, and_iff_right_iff_imp]
        exact fun hi => hi.symm ▸ hsubset ht
      rw [hs]
      exact hA.card_filter_eigenvalues_eq rfl t

/-- Multiplicity agreement at each energy gives the same window
dimension, even between spaces of different dimensions. -/
theorem finrank_spectralSubspace_eq_of_eigenspaces {A : E →ₗ[ℝ] E} {B : F →ₗ[ℝ] F}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {s : Set ℝ}
    (h : ∀ t ∈ s, Module.finrank ℝ (eigenspace A t) = Module.finrank ℝ (eigenspace B t)) :
    Module.finrank ℝ (spectralSubspace A s) = Module.finrank ℝ (spectralSubspace B s) := by
  classical
  let f : Fin (Module.finrank ℝ E) → ℝ := hA.eigenvalues rfl
  let g : Fin (Module.finrank ℝ F) → ℝ := hB.eigenvalues rfl
  let levels := (Finset.univ.image f ∪ Finset.univ.image g).filter (· ∈ s)
  have hsubset : ↑levels ⊆ s := fun t ht => (Finset.mem_filter.mp ht).2
  have hf : ∀ i, f i ∈ s → f i ∈ levels := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩
  have hg : ∀ i, g i ∈ s → g i ∈ levels := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩
  rw [finrank_spectralSubspace_eq_sum A hA s levels hf hsubset,
    finrank_spectralSubspace_eq_sum B hB s levels hg hsubset]
  exact Finset.sum_congr rfl fun t ht => h t (hsubset ht)

variable {e o : Type*} [Fintype e] [Fintype o] [DecidableEq e] [DecidableEq o]

theorem finrank_spectralSubspace_toEuclideanLin (A : Matrix e e ℝ) (hA : A.IsHermitian) (s : Set ℝ) :
    Module.finrank ℝ (spectralSubspace A.toEuclideanLin s) = {i | hA.eigenvalues i ∈ s}.ncard := by
  classical
  let hlin := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let iso : Fin (Fintype.card e) ≃ e := Fintype.equivOfCardEq (Fintype.card_fin _)
  let iso' : Fin (Module.finrank ℝ (EuclideanSpace ℝ e)) ≃ Fin (Fintype.card e) :=
    finCongr finrank_euclideanSpace
  have hp (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ e))) :
      hlin.eigenvalues rfl i ∈ s ↔ hA.eigenvalues (iso (iso' i)) ∈ s := by
    simp only [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀, iso,
      Equiv.symm_apply_apply]
    have heq (n : ℕ) (hn : Module.finrank ℝ (EuclideanSpace ℝ e) = n) :
        hlin.eigenvalues rfl i = hlin.eigenvalues hn (finCongr hn i) := by
      subst n
      rfl
    rw [heq _ finrank_euclideanSpace]
  rw [finrank_spectralSubspace _ hlin s, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Fintype.card_congr ((iso'.trans iso).subtypeEquiv hp)

theorem finrank_spectralSubspace_Ioc_eq_counts (A : Matrix e e ℝ) (hA : A.IsHermitian)
    {lo hi : ℝ} (hle : lo ≤ hi) :
    Module.finrank ℝ (spectralSubspace A.toEuclideanLin (Set.Ioc lo hi)) =
      strictCountAbove A lo - strictCountAbove A hi := by
  rw [finrank_spectralSubspace_toEuclideanLin A hA, strictCountAbove_eq _ hA, strictCountAbove_eq _ hA]
  have hset : {i | hA.eigenvalues i ∈ Set.Ioc lo hi} =
      {i | lo < hA.eigenvalues i} \ {i | hi < hA.eigenvalues i} := by
    ext i
    simp
  rw [hset]
  have hsub : {i | hi < hA.eigenvalues i} ⊆ {i | lo < hA.eigenvalues i} :=
    fun i hi' => hle.trans_lt hi'
  exact Set.ncard_sdiff hsub

theorem finrank_spectralSubspace_oddSquare_eq_evenSquare (B : Matrix e o ℝ)
    {a : o → ℝ} (ha : ∀ i, 0 ≤ a i) {s : Set ℝ} (hs : (0 : ℝ) ∉ s) :
    Module.finrank ℝ (spectralSubspace (oddSquare B a).toEuclideanLin s) =
      Module.finrank ℝ (spectralSubspace (evenSquare B a).toEuclideanLin s) := by
  have hD : (oddSquare B a).IsHermitian := by
    rw [oddSquare_eq_transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  have hM : (evenSquare B a).IsHermitian := by
    rw [evenSquare_eq_mul_transpose B ha, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  exact finrank_spectralSubspace_eq_of_eigenspaces (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) fun t ht =>
      finrank_eigenspace_oddSquare_eq_evenSquare B ha (fun he => hs (he ▸ ht))

end QuantumPercolation.Finite
