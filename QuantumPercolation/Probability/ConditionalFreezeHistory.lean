import QuantumPercolation.Probability.ConditionalFreeze

/-! The iterative freezing rule with batch selection before exposure. -/

namespace QuantumPercolation

variable {ι Box : Type*}

/-- The union of all failed child boxes, including those extending across
a face of a prospective parent. -/
def badSiteUnion (box : Box → Set ι) (failed : Box → Prop) : Set ι :=
  {x | ∃ Q, x ∈ box Q ∧ failed Q}

/-- The freezing recursion of Section 4.2. The child test uses the current frozen
set and its recorded values. The entire new set is selected at once. -/
def frozenStage (dist : ι → ι → ℕ) (box : ℕ → Box → Set ι)
    (failed : ℕ → Set ι → (ι → Bool) → Box → Prop)
    (scale radius cap : ℕ → ℕ) (sample : ι → Bool) : ℕ → Set ι
  | 0 => ∅
  | n + 1 =>
    let old := frozenStage dist box failed scale radius cap sample n
    let bad := badSiteUnion (box n) (failed n old sample)
    nextFrozen dist (scale n) (radius n) (cap n) bad old

theorem frozenStage_subset_succ (dist : ι → ι → ℕ) (box : ℕ → Box → Set ι)
    (failed : ℕ → Set ι → (ι → Bool) → Box → Prop)
    (scale radius cap : ℕ → ℕ) (sample : ι → Bool) (n : ℕ) :
    frozenStage dist box failed scale radius cap sample n ⊆
      frozenStage dist box failed scale radius cap sample (n + 1) :=
  fun _ hx => Or.inl hx

/-- Agreeing with the recorded values at the final stage reproduces every
earlier selection, in particular the final frozen set. There is no
condition on the values of any coordinates outside the recorded set. -/
theorem frozenStage_eq_of_agree (dist : ι → ι → ℕ) (box : ℕ → Box → Set ι)
    (failed : ℕ → Set ι → (ι → Bool) → Box → Prop)
    (scale radius cap : ℕ → ℕ)
    (hdepends : ∀ n F (sample sample' : ι → Bool), (∀ x ∈ F, sample' x = sample x) →
      ∀ Q, failed n F sample' Q ↔ failed n F sample Q)
    (sample sample' : ι → Bool) (n : ℕ)
    (hagree : ∀ x ∈ frozenStage dist box failed scale radius cap sample n, sample' x = sample x) :
    frozenStage dist box failed scale radius cap sample' n =
      frozenStage dist box failed scale radius cap sample n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let F := frozenStage dist box failed scale radius cap sample n
    have hprev : ∀ x ∈ F, sample' x = sample x := fun x hx =>
      hagree x (frozenStage_subset_succ dist box failed scale radius cap sample n hx)
    rw [frozenStage, frozenStage, ih hprev]
    have hbad : badSiteUnion (box n) (failed n F sample') =
        badSiteUnion (box n) (failed n F sample) := by
      ext x
      simp only [badSiteUnion, Set.mem_setOf_eq, hdepends n F sample sample' hprev]
    rw [hbad]

/-- An exposed record contains the value at each frozen site and no value
at each still-free site. -/
noncomputable def frozenRecord (F : Set ι) (sample : ι → Bool) : ι → Option Bool := by
  classical
  exact fun i => if i ∈ F then some (sample i) else none

/-- Conditioning on a specified freezing history fixes exactly its
recorded values. The adaptive choice of the sites imposes no extra
conditions on the free activations. -/
theorem frozenStage_record_eq_iff (dist : ι → ι → ℕ) (box : ℕ → Box → Set ι)
    (failed : ℕ → Set ι → (ι → Bool) → Box → Prop)
    (scale radius cap : ℕ → ℕ)
    (hdepends : ∀ n F (sample sample' : ι → Bool), (∀ x ∈ F, sample' x = sample x) →
      ∀ Q, failed n F sample' Q ↔ failed n F sample Q)
    (sample sample' : ι → Bool) (n : ℕ) :
    frozenRecord (frozenStage dist box failed scale radius cap sample' n) sample' =
        frozenRecord (frozenStage dist box failed scale radius cap sample n) sample ↔
      ∀ x ∈ frozenStage dist box failed scale radius cap sample n, sample' x = sample x := by
  classical
  constructor
  · intro h x hx
    have he := congrFun h x
    unfold frozenRecord at he
    rw [if_pos hx] at he
    split at he
    · exact Option.some.inj he
    · contradiction
  · intro h
    rw [frozenStage_eq_of_agree dist box failed scale radius cap hdepends sample sample' n h]
    funext x
    by_cases hx : x ∈ frozenStage dist box failed scale radius cap sample n
    · simp [frozenRecord, hx, h x hx]
    · simp [frozenRecord, hx]

/-- Locality of the actual freezing recursion before conditioning. A child
test uses its shapes and its old frozen records. Each next frozen decision
then only uses input data within the old dependence radius plus the child
diameter and the two radii in the freezing rule. -/
theorem frozenStage_mem_congr_near {Shape : Type*}
    (dist : ι → ι → ℕ) (hsym : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (box : ℕ → Box → Set ι)
    (test : (ι → Shape) → ℕ → Set ι → (ι → Bool) → Box → Prop)
    (scale radius cap childDiameter dependence : ℕ → ℕ)
    (hchild : ∀ n Q x y, x ∈ box n Q → y ∈ box n Q → dist x y ≤ childDiameter n)
    (hrec : ∀ n, radius n + scale n + childDiameter n + dependence n ≤ dependence (n + 1))
    (htest : ∀ n Q F F' (shape shape' : ι → Shape) (sample sample' : ι → Bool),
      (∀ x ∈ box n Q, shape x = shape' x ∧ frozenRecord F sample x = frozenRecord F' sample' x) →
        (test shape n F sample Q ↔ test shape' n F' sample' Q))
    (shape shape' : ι → Shape) (sample sample' : ι → Bool) (n : ℕ) (x : ι)
    (hlocal : ∀ y, dist x y ≤ dependence n → shape y = shape' y ∧ sample y = sample' y) :
    x ∈ frozenStage dist box (test shape) scale radius cap sample n ↔
      x ∈ frozenStage dist box (test shape') scale radius cap sample' n := by
  classical
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let F := frozenStage dist box (test shape) scale radius cap sample n
    let F' := frozenStage dist box (test shape') scale radius cap sample' n
    have hrecₙ := hrec n
    have hold : x ∈ F ↔ x ∈ F' := ih x (fun y hy => hlocal y (by omega))
    change x ∈ nextFrozen dist (scale n) (radius n) (cap n)
        (badSiteUnion (box n) (test shape n F sample)) F ↔
      x ∈ nextFrozen dist (scale n) (radius n) (cap n)
        (badSiteUnion (box n) (test shape' n F' sample')) F'
    apply mem_nextFrozen_congr dist _ _ _ hsym htri x hold
    intro z hz
    have htests (Q : Box) (hQ : z ∈ box n Q) :
        test shape n F sample Q ↔ test shape' n F' sample' Q := by
      apply htest
      intro y hy
      have hzy := hchild n Q z y hQ hy
      have hxy := htri x z y
      obtain ⟨hshape, hsample⟩ := hlocal y (by omega)
      have hFy : y ∈ F ↔ y ∈ F' := by
        apply ih y
        intro w hw
        have hxw := htri x y w
        exact hlocal w (by omega)
      exact ⟨hshape, by by_cases h : y ∈ F <;> simp [frozenRecord, h, ← hFy, hsample]⟩
    constructor <;> rintro ⟨Q, hQ, hf⟩
    · exact ⟨Q, hQ, (htests Q hQ).mp hf⟩
    · exact ⟨Q, hQ, (htests Q hQ).mpr hf⟩

end QuantumPercolation
