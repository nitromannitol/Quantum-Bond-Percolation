import QuantumPercolation.Probability.ConditionalMarks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! Finite coordinate products and their preservation under adaptive reveals. -/

namespace QuantumPercolation.FiniteLaw

/-- The finite product of a family of coordinate laws. -/
def product {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (P : ∀ i, FiniteLaw (γ i)) : FiniteLaw (∀ i, γ i) where
  mass w := ∏ i, (P i).mass (w i)
  mass_nonneg w := Finset.prod_nonneg (fun i _ => (P i).mass_nonneg (w i))
  sum_mass := by
    rw [← Fintype.prod_sum]
    simp only [sum_mass, Finset.prod_const_one]

theorem mass_map_equiv {α β : Type*} [Fintype α] [Fintype β] (P : FiniteLaw α)
    (e : α ≃ β) (b : β) : (P.map e).mass b = P.mass (e.symm b) := by
  classical
  have he (a : α) : e a = b ↔ e.symm b = a := eq_comm.trans e.symm_apply_eq.symm
  simp only [map, he, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Disjoint coordinate blocks have independent product laws. -/
theorem product_sum {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq ι] [DecidableEq κ]
    (P : ι → FiniteLaw γ) (Q : κ → FiniteLaw γ) :
    ((product P).joint (fun _ => product Q)).map
      (fun xy : (ι → γ) × (κ → γ) => Sum.elim xy.1 xy.2) =
      product (Sum.elim P Q) := by
  let e : ((ι → γ) × (κ → γ)) ≃ (ι ⊕ κ → γ) :=
    { toFun := fun xy => Sum.elim xy.1 xy.2
      invFun := fun w => (w ∘ Sum.inl, w ∘ Sum.inr)
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun i => by cases i <;> rfl }
  apply FiniteLaw.ext
  intro w
  change (((product P).joint (fun _ => product Q)).map e).mass w = _
  rw [mass_map_equiv]
  simp only [joint, product, Fintype.prod_sum_type]
  rfl

theorem prob_map {α β : Type*} [Fintype α] [Fintype β] (P : FiniteLaw α)
    (f : α → β) (s : β → Prop) : (P.map f).prob s = P.prob (s ∘ f) := by
  classical
  exact P.expect_map f (fun b => if s b then 1 else 0)

theorem prob_joint_sep {α β : Type*} [Fintype α] [Fintype β]
    (P : FiniteLaw α) (Q : FiniteLaw β) (s : α → Prop) (t : β → Prop) :
    (P.joint fun _ => Q).prob (fun ab => s ab.1 ∧ t ab.2) = P.prob s * Q.prob t := by
  classical
  unfold prob
  rw [expect_joint, ← expect_mul_const]
  apply congrArg (P.expect)
  funext a
  by_cases ha : s a <;> simp [ha, expect]

/-- Run a deterministic query rule that only reads the accumulated
transcript. A rule can stop by returning none. -/
def adaptiveTrace {ι γ : Type*} (query : List (ι × γ) → Option ι) :
    ℕ → (ι → γ) → List (ι × γ)
  | 0, _ => []
  | n + 1, w =>
    let prev := adaptiveTrace query n w
    match query prev with
    | none => prev
    | some i => prev ++ [(i, w i)]

theorem adaptiveTrace_mem_succ {ι γ : Type*} (query : List (ι × γ) → Option ι) (n : ℕ)
    (w : ι → γ) {record : ι × γ} (h : record ∈ adaptiveTrace query n w) :
    record ∈ adaptiveTrace query (n + 1) w := by
  rw [adaptiveTrace]
  split
  · exact h
  · exact List.mem_append_left _ h

theorem adaptiveTrace_correct {ι γ : Type*} (query : List (ι × γ) → Option ι) (n : ℕ)
    (w : ι → γ) {record : ι × γ} (h : record ∈ adaptiveTrace query n w) :
    w record.1 = record.2 := by
  induction n with
  | zero => simp [adaptiveTrace] at h
  | succ n ih =>
    rw [adaptiveTrace] at h
    split at h
    · exact ih h
    · rw [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact ih h
      · rfl

/-- Matching the recorded values is sufficient for reproducing the whole
query transcript, including the adaptively chosen sites. -/
theorem adaptiveTrace_eq_of_agrees {ι γ : Type*} (query : List (ι × γ) → Option ι) (n : ℕ)
    (w w' : ι → γ) (h : ∀ record ∈ adaptiveTrace query n w, w' record.1 = record.2) :
    adaptiveTrace query n w' = adaptiveTrace query n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have heq := ih fun _ hr => h _ (adaptiveTrace_mem_succ query n w hr)
    simp only [adaptiveTrace, heq]
    generalize hq : query (adaptiveTrace query n w) = opt
    cases opt with
    | none => rfl
    | some i =>
      have hi := h (i, w i) (by rw [adaptiveTrace, hq]; simp)
      change w' i = w i at hi
      change adaptiveTrace query n w ++ [(i, w' i)] = adaptiveTrace query n w ++ [(i, w i)]
      rw [hi]

/-- All extensions matching the transcript produce that transcript, and
any sample producing it has the recorded coordinate values. -/
theorem adaptiveTrace_eq_iff {ι γ : Type*} (query : List (ι × γ) → Option ι) (n : ℕ)
    (w w' : ι → γ) :
    adaptiveTrace query n w' = adaptiveTrace query n w ↔
      ∀ record ∈ adaptiveTrace query n w, w' record.1 = record.2 := by
  refine ⟨?_, adaptiveTrace_eq_of_agrees query n w w'⟩
  intro heq record hr
  exact adaptiveTrace_correct query n w' (heq.symm ▸ hr)

/-- Conditioning on an adaptive transcript preserves the entire unseen
product law. The split into seen and unseen coordinates can be chosen for
each fixed transcript. The equality is written before division by the
probability of the transcript. -/
theorem adaptiveTrace_unseen_product {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq ι] [DecidableEq κ]
    (P : ι → FiniteLaw γ) (Q : κ → FiniteLaw γ)
    (query : List ((ι ⊕ κ) × γ) → Option (ι ⊕ κ)) (n : ℕ)
    (reference : ι ⊕ κ → γ)
    (hseen : ∀ record ∈ adaptiveTrace query n reference, ∃ i, record.1 = Sum.inl i)
    (event : (κ → γ) → Prop) :
    (product (Sum.elim P Q)).prob (fun w =>
      adaptiveTrace query n w = adaptiveTrace query n reference ∧ event (w ∘ Sum.inr)) =
      (product (Sum.elim P Q)).prob (fun w =>
        adaptiveTrace query n w = adaptiveTrace query n reference) * (product Q).prob event := by
  let seen : (ι → γ) → Prop := fun l =>
    ∀ record ∈ adaptiveTrace query n reference, ∀ i, record.1 = Sum.inl i → l i = record.2
  let R := (product P).joint (fun _ => product Q)
  let f := fun ab : (ι → γ) × (κ → γ) => Sum.elim ab.1 ab.2
  have heq (ab : (ι → γ) × (κ → γ)) :
      adaptiveTrace query n (f ab) = adaptiveTrace query n reference ↔ seen ab.1 := by
    rw [adaptiveTrace_eq_iff]
    constructor
    · intro h record hr i hi
      simpa only [hi, f, Sum.elim_inl] using h record hr
    · intro h record hr
      obtain ⟨i, hi⟩ := hseen record hr
      simpa only [hi, f, Sum.elim_inl] using h record hr i hi
  rw [← product_sum, prob_map, prob_map]
  change R.prob (fun ab => adaptiveTrace query n (f ab) = adaptiveTrace query n reference ∧
      event ab.2) =
    R.prob (fun ab => adaptiveTrace query n (f ab) = adaptiveTrace query n reference) *
      (product Q).prob event
  simp only [heq]
  rw [show R = (product P).joint (fun _ => product Q) from rfl, prob_joint_sep]
  have hfst : R.prob (fun ab => seen ab.1) = (product P).prob seen := by
    classical
    unfold prob R
    rw [expect_joint]
    simp only [expect]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : seen a
    · simp only [if_pos ha, mul_one, (product Q).sum_mass]
    · simp only [if_neg ha, mul_zero, Finset.sum_const_zero]
  rw [hfst]

end QuantumPercolation.FiniteLaw
