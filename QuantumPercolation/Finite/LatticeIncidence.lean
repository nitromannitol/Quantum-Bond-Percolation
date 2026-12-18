import QuantumPercolation.Cells
import QuantumPercolation.Finite.Bounds

/-! Finite odd boxes with all possible even neighbors retained, as in
Section 2.1. The patterns and their activation variables are separate. -/

namespace QuantumPercolation.Finite

open LatticeProb Matrix
open scoped Matrix

variable {d : ℕ}

/-- A possible even neighbor of an odd site, with true for the positive step. -/
def starNeighbor (x : OddSite d) (k : Fin d × Bool) : EvenSite d :=
  if k.2 then ⟨x.val + unit k.1, fun h => (odd_add_unit x.val k.1).mp h x.property⟩
  else ⟨x.val - unit k.1, fun h => (odd_sub_unit x.val k.1).mp h x.property⟩

theorem starNeighbor_injective (x : OddSite d) : Function.Injective (starNeighbor x) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hcoord := congrFun (congrArg Subtype.val h) i
  by_cases hij : i = j
  · subst j
    cases s <;> cases t <;> simp [starNeighbor, unit] at hcoord ⊢ <;> omega
  · exfalso
    cases s <;> cases t <;>
      simp [starNeighbor, unit, hij] at hcoord

theorem starNeighbor_injective_site (k : Fin d × Bool) :
    Function.Injective (fun x : OddSite d => starNeighbor x k) := by
  intro x y h
  apply Subtype.ext
  obtain ⟨i, s⟩ := k
  cases s <;> simpa [starNeighbor] using congrArg Subtype.val h

/-- All possible even neighbors of the finite set of odd columns,
independent of which bonds are open. -/
def evenNeighbors (Q : Finset (OddSite d)) : Finset (EvenSite d) :=
  Q.biUnion (fun x => Finset.univ.image (starNeighbor x))

theorem starNeighbor_mem_evenNeighbors {Q : Finset (OddSite d)} {x : OddSite d}
    (hx : x ∈ Q) (k : Fin d × Bool) : starNeighbor x k ∈ evenNeighbors Q :=
  Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩

/-- A choice of star patterns, prior to the activation step. -/
abbrev StarPatterns (d : ℕ) := OddSite d → (Fin d × Bool) → Bool

/-- Integer incidence entries count the direction to an even neighbor
if the pattern keeps that direction. -/
def starIncidenceInt (Q : Finset (OddSite d)) (b : StarPatterns d) :
    Matrix (evenNeighbors Q) Q ℤ := fun y x =>
  ∑ k : Fin d × Bool, if starNeighbor x.val k = y.val ∧ b x.val k = true then 1 else 0

def starIncidence (Q : Finset (OddSite d)) (b : StarPatterns d) :
    Matrix (evenNeighbors Q) Q ℝ :=
  (starIncidenceInt Q b).map (Int.castRingHom ℝ)

theorem starIncidence_apply (Q : Finset (OddSite d)) (b : StarPatterns d)
    (y : evenNeighbors Q) (x : Q) :
    starIncidence Q b y x =
      ∑ k : Fin d × Bool, if starNeighbor x.val k = y.val ∧ b x.val k = true then 1 else 0 := by
  simp only [starIncidence, Matrix.map_apply, starIncidenceInt, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> norm_num

private theorem sum_ite_le_one {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (h : ∀ i j, p i → p j → i = j) :
    ∑ i, (if p i then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases he : ∃ i, p i
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hi]
    · intro j _ hji
      exact if_neg fun hj => hji (h j i hj hi)
  · simp [show ∀ i, ¬ p i from fun i hi => he ⟨i, hi⟩]

theorem starIncidence_nonneg (Q : Finset (OddSite d)) (b : StarPatterns d)
    (y : evenNeighbors Q) (x : Q) : 0 ≤ starIncidence Q b y x := by
  rw [starIncidence_apply]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem starIncidence_row_sum_le (Q : Finset (OddSite d)) (b : StarPatterns d) (y : evenNeighbors Q) :
    ∑ x : Q, starIncidence Q b y x ≤ 2 * (d : ℝ) := by
  simp only [starIncidence_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin d × Bool, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      exact sum_ite_le_one _ fun x z hx hz => Subtype.ext
        (starNeighbor_injective_site k (hx.1.trans hz.1.symm))
    _ = _ := by simp [Fintype.card_prod, mul_comm]

theorem starIncidence_column_sum_le (Q : Finset (OddSite d)) (b : StarPatterns d) (x : Q) :
    ∑ y : evenNeighbors Q, starIncidence Q b y x ≤ 2 * (d : ℝ) := by
  simp only [starIncidence_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin d × Bool, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      exact sum_ite_le_one _ fun y z hy hz => Subtype.ext (hy.1.symm.trans hz.1)
    _ = _ := by simp [Fintype.card_prod, mul_comm]

theorem starGram_row_sum_le (Q : Finset (OddSite d)) (b : StarPatterns d) (x : Q) :
    ∑ z : Q, gram (starIncidence Q b) x z ≤ (2 * (d : ℝ)) ^ 2 := by
  rw [pow_two]
  exact sum_gram_le _ (starIncidence_nonneg Q b) (by positivity)
    (starIncidence_row_sum_le Q b) (starIncidence_column_sum_le Q b) x

theorem starGram_column_sum_le (Q : Finset (OddSite d)) (b : StarPatterns d) (x : Q) :
    ∑ z : Q, gram (starIncidence Q b) z x ≤ (2 * (d : ℝ)) ^ 2 := by
  change (∑ z : Q, (gram (starIncidence Q b)).transpose x z) ≤ _
  rw [gram_transpose]
  exact starGram_row_sum_le Q b x

theorem starGram_map_int (Q : Finset (OddSite d)) (b : StarPatterns d) :
    ((starIncidenceInt Q b).transpose * starIncidenceInt Q b).map (Int.castRingHom ℝ) =
      gram (starIncidence Q b) := by
  rw [Matrix.map_mul]
  rfl

private theorem exists_starNeighbor_of_incidence_ne_zero {Q : Finset (OddSite d)} {b : StarPatterns d}
    {y : evenNeighbors Q} {x : Q} (h : starIncidence Q b y x ≠ 0) :
    ∃ k, starNeighbor x.val k = y.val := by
  by_contra hn
  apply h
  rw [starIncidence_apply]
  exact Finset.sum_eq_zero fun k _ => if_neg fun hk => hn ⟨k, hk.1⟩

/-- A pair of odd sites sharing an even neighbor has lattice sup
distance at most two. -/
theorem latticeDist_le_two_of_starNeighbor_eq {x z : OddSite d} {k l : Fin d × Bool}
    (h : starNeighbor x k = starNeighbor z l) : latticeDist x.val z.val ≤ 2 := by
  rw [latticeDist_le_iff]
  intro i
  obtain ⟨k, ks⟩ := k
  obtain ⟨l, ls⟩ := l
  have hcoord := congrFun (congrArg Subtype.val h) i
  cases ks <;> cases ls <;>
    simp only [starNeighbor, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.sub_apply,
      unit, Pi.single_apply] at hcoord <;>
    split_ifs at hcoord <;> omega

/-- Range one of the finite Gram matrix in the manuscript's cell metric. -/
theorem cellDist_le_one_of_starGram_ne_zero (Q : Finset (OddSite d)) (b : StarPatterns d)
    {x z : Q} (h : gram (starIncidence Q b) x z ≠ 0) :
    cellDist ((cellEquiv d).symm x.val) ((cellEquiv d).symm z.val) ≤ 1 := by
  have hmeet : ∃ y : evenNeighbors Q, starIncidence Q b y x ≠ 0 ∧ starIncidence Q b y z ≠ 0 := by
    by_contra hn
    apply h
    rw [gram_apply]
    apply Finset.sum_eq_zero
    intro y _
    by_contra hprod
    exact hn ⟨y, fun hx => hprod (by rw [hx, zero_mul]), fun hz => hprod (by rw [hz, mul_zero])⟩
  obtain ⟨y, hx, hz⟩ := hmeet
  obtain ⟨k, hk⟩ := exists_starNeighbor_of_incidence_ne_zero hx
  obtain ⟨l, hl⟩ := exists_starNeighbor_of_incidence_ne_zero hz
  apply cellDist_le_one
  change latticeDist ((cellEquiv d) ((cellEquiv d).symm x.val)).val
    ((cellEquiv d) ((cellEquiv d).symm z.val)).val ≤ 2
  rw [(cellEquiv d).apply_symm_apply, (cellEquiv d).apply_symm_apply]
  exact latticeDist_le_two_of_starNeighbor_eq (hk.trans hl.symm)

/-- The unique direction connecting the odd column to the even row, when
the pair is adjacent. This is independent of the star patterns. -/
noncomputable def incidenceDirection (Q : Finset (OddSite d)) (y : evenNeighbors Q) (x : Q) :
    Option (Fin d × Bool) := by
  classical
  exact if h : ∃ k, starNeighbor x.val k = y.val then some (Classical.choose h) else none

theorem incidenceDirection_eq_some_iff (Q : Finset (OddSite d)) (y : evenNeighbors Q) (x : Q)
    (k : Fin d × Bool) :
    incidenceDirection Q y x = some k ↔ starNeighbor x.val k = y.val := by
  classical
  unfold incidenceDirection
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · exact fun hk => starNeighbor_injective x.val ((Classical.choose_spec h).trans hk.symm)
  · simp [show starNeighbor x.val k ≠ y.val from fun hk => h ⟨k, hk⟩]

theorem starIncidence_apply_incidenceDirection (Q : Finset (OddSite d)) (b : StarPatterns d)
    (y : evenNeighbors Q) (x : Q) :
    starIncidence Q b y x =
      match incidenceDirection Q y x with
      | none => 0
      | some k => if b x.val k then 1 else 0 := by
  rw [starIncidence_apply]
  cases hd : incidenceDirection Q y x with
  | none =>
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg fun hk => by rw [(incidenceDirection_eq_some_iff Q y x k).mpr hk.1] at hd; cases hd
  | some k =>
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [(incidenceDirection_eq_some_iff Q y x k).mp hd]
    · intro j _ hj
      exact if_neg fun hj' => hj (starNeighbor_injective x.val
        (hj'.1.trans ((incidenceDirection_eq_some_iff Q y x k).mp hd).symm))

/-- The actual bond bits read in the star coordinates. -/
def configStars (ω : Config d) : StarPatterns d :=
  fun x k => ω (starBondEquiv d (x, k))

/-- Zero-one activation of a family of patterns. -/
def activatedStars (b : StarPatterns d) (a : OddSite d → Bool) : StarPatterns d :=
  fun x k => a x && b x k

/-- The real weights associated with the binary activations. -/
def activationValues (Q : Finset (OddSite d)) (a : OddSite d → Bool) : Q → ℝ :=
  fun x => if a x.val then 1 else 0

theorem starIncidence_activatedStars (Q : Finset (OddSite d)) (b : StarPatterns d)
    (a : OddSite d → Bool) :
    starIncidence Q (activatedStars b a) = starIncidence Q b * diagonal (activationValues Q a) := by
  ext y x
  simp only [Matrix.mul_diagonal, starIncidence_apply_incidenceDirection]
  cases incidenceDirection Q y x with
  | none => simp
  | some k =>
    cases h : a x.val <;> cases hb : b x.val k <;> simp [activatedStars, activationValues, h, hb]

theorem starGram_activatedStars_eq_oddSquare (Q : Finset (OddSite d)) (b : StarPatterns d)
    (a : OddSite d → Bool) :
    gram (starIncidence Q (activatedStars b a)) = oddSquare (starIncidence Q b) (activationValues Q a) := by
  rw [starIncidence_activatedStars, oddSquare_eq_transpose_mul, gram]
  have hs : Real.sqrt ∘ activationValues Q a = activationValues Q a := by
    funext x
    cases h : a x.val <;> simp [activationValues, h]
  rw [hs]

/-- The all-open Gram matrix contains the fixed-label step along a cell
axis with weight at least one. -/
theorem starGram_allOpen_axis_ge_one (Q : Finset (OddSite d)) (x z : Q) (i : Fin d)
    (hz : z.val.val = x.val.val + 2 • unit i) :
    1 ≤ gram (starIncidence Q (fun _ _ => true)) x z := by
  let y : evenNeighbors Q := ⟨starNeighbor x.val (i, true), starNeighbor_mem_evenNeighbors x.property _⟩
  have hx : starNeighbor x.val (i, true) = y.val := rfl
  have hz' : starNeighbor z.val (i, false) = y.val := by
    apply Subtype.ext
    simp [starNeighbor, y, hz, two_smul, ← add_assoc]
  have hb (u : Q) (k : Fin d × Bool) (h : starNeighbor u.val k = y.val) :
      starIncidence Q (fun _ _ => true) y u = 1 := by
    rw [starIncidence_apply_incidenceDirection, (incidenceDirection_eq_some_iff Q y u k).mpr h]
    rfl
  rw [gram_apply]
  have h := Finset.single_le_sum
    (f := fun y : evenNeighbors Q =>
      starIncidence Q (fun _ _ => true) y x * starIncidence Q (fun _ _ => true) y z)
    (fun j _ => mul_nonneg (starIncidence_nonneg Q _ j x) (starIncidence_nonneg Q _ j z))
    (Finset.mem_univ y)
  rwa [hb x _ hx, hb z _ hz', one_mul] at h

end QuantumPercolation.Finite
