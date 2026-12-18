import QuantumPercolation.Finite.GlueWeight
import QuantumPercolation.Finite.CutCommutator
import QuantumPercolation.Finite.ProjectedColumn
import QuantumPercolation.Finite.ProjectedMatrix
import QuantumPercolation.Contraction

/-! The deterministic weighted maximum argument in the larger box. -/

namespace QuantumPercolation.Finite

open Matrix
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Gluing a projected resolvent column using the old-scale weighted
contraction, the enlarged projection radius, and the parent norm bound.
The cost is explicitly the exceptional-site interval length and the
parent inverse-gap exponent. -/
theorem projected_column_glue
    (dist : ι → ι → ℕ) (hsymm : ∀ i j, dist i j = dist j i)
    (htri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (G : Finset ι) (h R D₀ L : ℕ) (hR : D₀ ≤ R) (hhR : D₀ + 2*h ≤ 2*R)
    (D S : Matrix ι ι ℝ) (U V : Submodule ℝ (EuclideanSpace ℝ ι)) (hUV : U ≤ V)
    (t m Γ : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) (hΓ : 0 ≤ Γ)
    (hrow : ∀ i, ∑ j, |D i j| ≤ Γ)
    (hrange : ∀ i j, D i j ≠ 0 → dist i j ≤ 1)
    (hP : ∀ i j, D₀ < dist i j → complementaryProjectionMatrix V i j = 0)
    (hlocal : LocalContraction dist G h D U t m)
    (hinv : IsProjectedInverse V (t • (1 : Matrix ι ι ℝ) - D) S)
    (hnorm : ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.exp (Real.sqrt L))
    (hsmall : Real.exp (Real.sqrt L) * Real.sqrt (Fintype.card ι) *
      Γ * Real.exp (-m * ((R : ℝ) - 1)) < 1)
    (y i : ι) :
    |S i y| ≤ Real.exp (2 * ((G.card : ℝ) + 1) * R + Real.sqrt L - m * (dist i y : ℝ)) := by
  let r : ι → ℕ := fun x => dist x y
  let B := decreasingEdges G r R
  let φ : ι → ℝ := fun x => glueWeight B (r x)
  let g := S *ᵥ Pi.single y 1
  let P := complementaryProjectionMatrix V
  let M := t • (1 : Matrix ι ι ℝ) - D
  let N := fieldMax Finset.univ (weightField m φ g)
  obtain ⟨hSM, _, _⟩ := projectedInverse_matrix_identities hinv
  obtain ⟨hMg, hPg, hgperp⟩ := projectedInverse_column hinv y
  have hrad (x z : ι) : r x ≤ r z + dist x z ∧ r z ≤ r x + dist x z := by
    exact ⟨by have := htri x z y; dsimp [r]; omega,
      by have := htri z x y; rw [hsymm z x] at this; dsimp [r]; omega⟩
  have hφ (x z : ι) : φ x - φ z ≤ (dist x z : ℝ) := by
    have h := abs_glueWeight_sub_le B (r x) (r z)
    have hr₁ : (r x : ℝ) ≤ (r z : ℝ) + dist x z := by exact_mod_cast (hrad x z).1
    have hr₂ : (r z : ℝ) ≤ (r x : ℝ) + dist x z := by exact_mod_cast (hrad x z).2
    exact (le_abs_self _).trans (h.trans (abs_le.mpr ⟨by linarith, by linarith⟩))
  have hφupper (x : ι) : φ x ≤ (r x : ℝ) := (glueWeight_bounds B (r x)).2
  have hφlower (x : ι) : (r x : ℝ) - 2 * (G.card : ℝ) * R ≤ φ x := by
    have hb : (B.card : ℝ) ≤ (G.card : ℝ) * R := by
      exact_mod_cast card_decreasingEdges_le G r R
    linarith [(glueWeight_bounds B (r x)).1]
  have hgEntry (x : ι) : g x = S x y := by simp [g]
  have hgNorm (x : ι) : |g x| ≤ Real.exp (Real.sqrt L) :=
    (congrArg abs (hgEntry x)).le.trans ((abs_entry_le_opNorm_toEuclideanLin S x y).trans hnorm)
  have hmax (x : ι) : Real.exp (m * φ x) * |g x| ≤ N := by
    simpa only [N, weightField, abs_mul, abs_of_pos (Real.exp_pos _)] using
      le_fieldMax (weightField m φ g) (Finset.mem_univ x)
  have hN : N ≤ Real.exp (2 * (R : ℝ) + Real.sqrt L) := by
    by_cases hpos : 0 < N
    · obtain ⟨x, _, hx⟩ := fieldMax_attained hpos
      change N = |weightField m φ g x| at hx
      rw [weightField, abs_mul, abs_of_pos (Real.exp_pos _)] at hx
      by_cases hnear : r x ≤ 2*R
      · have hrx : (r x : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hnear
        have hw : m * φ x ≤ 2 * (R : ℝ) := calc
          _ ≤ m * (r x : ℝ) := mul_le_mul_of_nonneg_left (hφupper x) hm
          _ ≤ (r x : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hm'
          _ ≤ _ := hrx
        rw [hx, Real.exp_add]
        exact mul_le_mul (Real.exp_le_exp.mpr hw) (hgNorm x) (abs_nonneg _) (Real.exp_pos _).le
      · have hxG : x ∈ G := by
          by_contra hxG
          have hhom : ∀ z, dist x z ≤ 2*h → (M *ᵥ g) z = 0 := by
            intro z hz
            have hzfar : D₀ < r z := by
              have h := (hrad x z).1
              omega
            rw [hMg, Matrix.mulVec_single_one]
            exact hP z y hzfar
          have hcon := hlocal g (Submodule.orthogonal_le hUV hgperp) x hxG hhom φ hφ
          change |weightField m φ g x| ≤ 1/2 * N at hcon
          simp only [weightField, abs_mul, abs_of_pos (Real.exp_pos _)] at hcon
          rw [← hx] at hcon
          linarith
        let b := r x - R
        have hcutSource : diagonal (radialCut r b) *ᵥ (P *ᵥ Pi.single y 1) = 0 := by
          apply radialCut_source_eq_zero
          intro j hj
          apply hP
          change D₀ < r j
          dsimp [b] at hj
          omega
        have hrowCut : (P *ᵥ (diagonal (radialCut r b) *ᵥ g)) x = g x := by
          rw [radialCut_projection_apply P r b g x _]
          · exact congrFun hPg x
          · intro j hne
            have hdist : dist x j ≤ D₀ := le_of_not_gt (fun hh => hne (hP x j hh))
            have h := (hrad x j).1
            dsimp [b]
            omega
        have hcut := projected_cut_eq_commutator D P S t r b g y hSM hMg hcutSource
        have hgx : (S *ᵥ (cutCommutator D r b *ᵥ g)) x = g x :=
          (congrFun hcut x).symm.trans hrowCut
        have hweightB : glueWeight B b = φ x + R :=
          glueWeight_decreasing_interval G r R hxG (by omega)
        have hdec (j : ι) (hj₁ : b ≤ r j + 1) (hj₂ : r j ≤ b + 1) :
            |g j| ≤ Real.exp (-m * ((R : ℝ) - 1)) * |g x| := by
          have habs : |(r j : ℝ) - b| ≤ 1 := by
            have hj₁' : (b : ℝ) ≤ (r j : ℝ) + 1 := by exact_mod_cast hj₁
            have hj₂' : (r j : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hj₂
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hrev : |(b : ℝ) - r j| ≤ 1 := by simpa only [abs_sub_comm] using habs
          have hψ := (abs_glueWeight_sub_le B b (r j)).trans hrev
          have hjφ : φ x + (R : ℝ) - 1 ≤ φ j := by
            have hψ' := (le_abs_self _).trans hψ
            rw [hweightB] at hψ'
            change φ x + (R : ℝ) - φ j ≤ 1 at hψ'
            linarith
          have he : Real.exp (m * (φ x + (R : ℝ) - 1)) * |g j| ≤
              Real.exp (m * φ x) * |g x| :=
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjφ hm))
              (abs_nonneg _)).trans ((hmax j).trans_eq hx)
          have he' : Real.exp (m * ((R : ℝ) - 1)) * |g j| ≤ |g x| := by
            apply (mul_le_mul_iff_of_pos_left (Real.exp_pos (m * φ x))).mp
            rw [← mul_assoc, ← Real.exp_add]
            rw [show m * φ x + m * ((R : ℝ) - 1) = m * (φ x + (R : ℝ) - 1) by ring]
            exact he
          rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
          exact he'
        let C := Real.exp (-m * ((R : ℝ) - 1)) * |g x|
        have hcomm := norm_cutCommutator_mulVec_le D r b hΓ
          (show 0 ≤ C by dsimp [C]; positivity) hrow
          (fun j k hk => ⟨(hrad j k).1.trans (Nat.add_le_add_left (hrange j k hk) _),
            (hrad j k).2.trans (Nat.add_le_add_left (hrange j k hk) _)⟩) g hdec
        let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (cutCommutator D r b *ᵥ g)
        have hgx' : (S.toEuclideanLin v) x = g x := hgx
        have hbnd : |g x| ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := by
          rw [← hgx', ← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ _).trans (S.toEuclideanLin.toContinuousLinearMap.le_opNorm v)
        have hposg : 0 < |g x| := by
          rw [hx] at hpos
          exact (pos_of_mul_pos_right hpos (Real.exp_pos _).le)
        have hcontr : |g x| < |g x| := calc
          _ ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := hbnd
          _ ≤ Real.exp (Real.sqrt L) * (Real.sqrt (Fintype.card ι) * (Γ * C)) :=
            mul_le_mul hnorm hcomm (norm_nonneg _) (Real.exp_pos _).le
          _ = (Real.exp (Real.sqrt L) * Real.sqrt (Fintype.card ι) *
              Γ * Real.exp (-m * ((R : ℝ) - 1))) * |g x| := by dsimp [C]; ring
          _ < _ := by simpa using mul_lt_mul_of_pos_right hsmall hposg
        exact False.elim ((lt_irrefl _) hcontr)
    · exact (le_of_not_gt hpos).trans (Real.exp_pos _).le
  have hbound : Real.exp (m * φ i) * |g i| ≤ Real.exp (2 * (R : ℝ) + Real.sqrt L) :=
    (hmax i).trans hN
  have hplain : |g i| ≤ Real.exp (2 * (R : ℝ) + Real.sqrt L - m * φ i) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hbound
  rw [← hgEntry]
  apply hplain.trans
  apply Real.exp_le_exp.mpr
  have hlow := mul_le_mul_of_nonneg_left (hφlower i) hm
  have hcost := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2 * (G.card : ℝ) * R by positivity)
  change 2 * (R : ℝ) + Real.sqrt L - m * φ i ≤
    2 * ((G.card : ℝ) + 1) * R + Real.sqrt L - m * (r i : ℝ)
  nlinarith only [hlow, hcost]

end QuantumPercolation.Finite
