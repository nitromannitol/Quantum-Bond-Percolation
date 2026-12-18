import QuantumPercolation.ScaleTest
import QuantumPercolation.Probability.BernoulliBond
import QuantumPercolation.Probability.ConditionalFreezeHistory

/-! The actual box test of Proposition 2.1 in the freezing recursion of Section 4.2. -/

namespace QuantumPercolation

open LatticeProb Set

variable {d : ℕ}

/-- Occupied frozen columns of the given odd cell box. -/
def testOccupied (C : Finset (CellIndex d)) (F : Set (CellIndex d)) (a : CellIndex d → Bool) :
    Set (Finite.oddCellSet C) :=
  {i | (cellEquiv d).symm i.val ∈ F ∧ a ((cellEquiv d).symm i.val) = true}

/-- Free columns of the same box. -/
def testFree (C : Finset (CellIndex d)) (F : Set (CellIndex d)) : Set (Finite.oddCellSet C) :=
  {i | (cellEquiv d).symm i.val ∉ F}

/-- The actual failed test depends only on the shape record and the old
frozen activation record inside this box. -/
theorem boxTest_congr_records (C : Finset (CellIndex d)) {F F' : Set (CellIndex d)}
    {shape shape' : CellIndex d → Star d} {a a' : CellIndex d → Bool}
    (s : ℕ) (z m : ℝ)
    (h : ∀ x ∈ C, shape x = shape' x ∧ frozenRecord F a x = frozenRecord F' a' x) :
    boxTest (Finite.oddCellSet C) (fun x => shape ((cellEquiv d).symm x))
        (testOccupied C F a) (testFree C F) s z m ↔
      boxTest (Finite.oddCellSet C) (fun x => shape' ((cellEquiv d).symm x))
        (testOccupied C F' a') (testFree C F') s z m := by
  classical
  let Q := Finite.oddCellSet C
  have hmem (i : Q) : (cellEquiv d).symm i.val ∈ C :=
    ((Finite.oddCellEquiv C).symm i).property
  have hrecord (x : CellIndex d) (hx : x ∈ C) :
      (x ∈ F ↔ x ∈ F') ∧ (x ∈ F → a x = a' x) := by
    have he := (h x hx).2
    by_cases hF : x ∈ F <;> by_cases hF' : x ∈ F'
    · simp only [frozenRecord, if_pos hF, if_pos hF', Option.some.injEq] at he
      exact ⟨by simp [hF,hF'], fun _ => he⟩
    · simp [frozenRecord, hF, hF'] at he
    · simp [frozenRecord, hF, hF'] at he
    · simp [hF,hF']
  have hO : testOccupied C F a = testOccupied C F' a' := by
    ext i
    let x := (cellEquiv d).symm i.val
    obtain ⟨hm, hv⟩ := hrecord x (hmem i)
    constructor
    · rintro ⟨hi, hb⟩
      exact ⟨hm.mp hi, (hv hi).symm.trans hb⟩
    · rintro ⟨hi, hb⟩
      exact ⟨hm.mpr hi, (hv (hm.mpr hi)).trans hb⟩
  have hA : testFree C F = testFree C F' := by
    ext i
    exact not_congr (hrecord _ (hmem i)).1
  have hB : Finite.starIncidence Q (fun x => shape ((cellEquiv d).symm x)) =
      Finite.starIncidence Q (fun x => shape' ((cellEquiv d).symm x)) := by
    ext y x
    simp only [Finite.starIncidence_apply, (h _ (hmem x)).1]
  change Finite.starIncidence (Finite.oddCellSet C) (fun x => shape ((cellEquiv d).symm x)) =
    Finite.starIncidence (Finite.oddCellSet C) (fun x => shape' ((cellEquiv d).symm x)) at hB
  simp only [boxTest, hB, hO, hA]

/-- Child box parameters outside the prescribed side range contribute
no site to the failed-child union. -/
noncomputable def scaleChildBox (h : ℕ) (Q : ℕ × Site d) : Set (CellIndex d) :=
  if h ≤ Q.1 ∧ Q.1 ≤ 100 * h then cellBox Q.2 Q.1 else ∅

noncomputable def failedActivationTest (shape : CellIndex d → Star d) (h : ℕ) (z m : ℝ)
    (F : Set (CellIndex d)) (a : CellIndex d → Bool) (Q : ℕ × Site d) : Prop :=
  h ≤ Q.1 ∧ Q.1 ≤ 100 * h ∧
    let C := cellBox Q.2 Q.1
    ¬ boxTest (Finite.oddCellSet C) (fun x => shape ((cellEquiv d).symm x))
      (testOccupied C F a) (testFree C F) h z m

theorem failedActivationTest_congr (h : ℕ) (z m : ℝ) (Q : ℕ × Site d)
    {F F' : Set (CellIndex d)} {a a' : CellIndex d → Bool}
    {shape shape' : CellIndex d → Star d}
    (hlocal : ∀ x ∈ scaleChildBox h Q, shape x = shape' x ∧
      frozenRecord F a x = frozenRecord F' a' x) :
    failedActivationTest shape h z m F a Q ↔ failedActivationTest shape' h z m F' a' Q := by
  by_cases hQ : h ≤ Q.1 ∧ Q.1 ≤ 100 * h
  · simp only [failedActivationTest, hQ.1, hQ.2, true_and]
    exact not_congr (boxTest_congr_records _ h z m
      (fun x hx => hlocal x (by simpa only [scaleChildBox, if_pos hQ, Finset.mem_coe] using hx)))
  · simp [failedActivationTest, ← and_assoc, hQ]

/-- The child box used by a test has cell diameter at most 100h. -/
theorem scaleChildBox_diameter (h : ℕ) (hh : 1 ≤ h) (Q : ℕ × Site d) {x y : CellIndex d}
    (hx : x ∈ scaleChildBox h Q) (hy : y ∈ scaleChildBox h Q) :
    cellDist x y ≤ 100 * h := by
  by_cases hQ : h ≤ Q.1 ∧ Q.1 ≤ 100 * h
  · have hx' : x ∈ cellBox Q.2 Q.1 := by simpa only [scaleChildBox, if_pos hQ, Finset.mem_coe] using hx
    have hy' : y ∈ cellBox Q.2 Q.1 := by simpa only [scaleChildBox, if_pos hQ, Finset.mem_coe] using hy
    apply max_le
    · rw [latticeDist_le_iff]
      intro i
      have hxᵢ := (mem_cellBox Q.2 Q.1 x).mp hx' i
      have hyᵢ := (mem_cellBox Q.2 Q.1 y).mp hy' i
      omega
    · split <;> omega
  · simp [scaleChildBox, hQ] at hx

/-- The actual deterministic freezing rule of Section 4.2 with the target energy,
child scales, rates and fixed shape field. The newly frozen sites are
chosen before any new activation bits are read. -/
noncomputable def activationFrozenStage (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (shape : CellIndex d → Star d) (a : CellIndex d → Bool) : ℕ → Set (CellIndex d) :=
  frozenStage cellDist (fun j => scaleChildBox (scales j))
    (fun j => failedActivationTest shape (scales j) z (rates j))
    (fun j => scales (j + 1)) (fun j => ⌊(scales (j + 1) : ℝ) ^ (13 / 20 : ℝ)⌋₊)
    (fun j => (scales j ^ (d + 1)) ^ 16) a

/-- The actual frozen choices when the canonical shape and activation
fields are indexed by odd sites, with selection geometry in cells. -/
noncomputable def oddActivationFrozenStage (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (shape : Finite.StarPatterns d) (a : OddSite d → Bool) : ℕ → Set (CellIndex d) :=
  activationFrozenStage scales rates z (shape ∘ cellEquiv d) (a ∘ cellEquiv d)

theorem activationFrozenStage_record_eq_iff (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (shape : CellIndex d → Star d) (a a' : CellIndex d → Bool) (n : ℕ) :
    frozenRecord (activationFrozenStage scales rates z shape a' n) a' =
        frozenRecord (activationFrozenStage scales rates z shape a n) a ↔
      ∀ x ∈ activationFrozenStage scales rates z shape a n, a' x = a x := by
  classical
  unfold activationFrozenStage
  apply frozenStage_record_eq_iff
  intro j F b b' hagree Q
  apply failedActivationTest_congr
  intro x _
  refine ⟨rfl, ?_⟩
  by_cases hx : x ∈ F
  · simp [frozenRecord, hx, hagree x hx]
  · simp [frozenRecord, hx]

/-- Membership in the actual stage-j frozen set is determined by the
canonical initial data within 1000 times the current scale. -/
theorem activationFrozenStage_mem_congr_near (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (hpos : ∀ n, 1 ≤ scales n) (hscale : ∀ n, 2 * scales n ≤ scales (n + 1))
    (shape shape' : CellIndex d → Star d) (a a' : CellIndex d → Bool) (n : ℕ) (x : CellIndex d)
    (hlocal : ∀ y, cellDist x y ≤ 1000 * scales n → shape y = shape' y ∧ a y = a' y) :
    x ∈ activationFrozenStage scales rates z shape a n ↔
      x ∈ activationFrozenStage scales rates z shape' a' n := by
  unfold activationFrozenStage
  apply frozenStage_mem_congr_near cellDist cellDist_comm cellDist_triangle
    (fun j => scaleChildBox (scales j))
    (fun b j => failedActivationTest b (scales j) z (rates j))
    (fun j => scales (j + 1))
    (fun j => ⌊(scales (j + 1) : ℝ) ^ (13 / 20 : ℝ)⌋₊)
    (fun j => (scales j ^ (d + 1)) ^ 16)
    (fun j => 100 * scales j) (fun j => 1000 * scales j)
  · intro j Q i k hi hk
    exact scaleChildBox_diameter (scales j) (hpos j) Q hi hk
  · intro j
    have hr₀ : (1 : ℝ) ≤ scales (j + 1) := by exact_mod_cast hpos (j + 1)
    have hr : ⌊(scales (j + 1) : ℝ) ^ (13 / 20 : ℝ)⌋₊ ≤ scales (j + 1) := by
      have he : (scales (j + 1) : ℝ) ^ (13 / 20 : ℝ) ≤ scales (j + 1) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr₀
          (by norm_num : (13 / 20 : ℝ) ≤ 1)
      exact_mod_cast (Nat.floor_le (by positivity) |>.trans he)
    have hs := hscale j
    omega
  · intro j Q F F' b b' sample sample' he
    exact failedActivationTest_congr (scales j) z (rates j) Q he
  · exact hlocal

/-- The actual exceptional-site set at a scale is the union of the
failed children, including children outside a prospective parent. -/
noncomputable def activationBadSites (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (shape : CellIndex d → Star d) (a : CellIndex d → Bool) (n : ℕ) : Set (CellIndex d) :=
  badSiteUnion (scaleChildBox (scales n))
    (failedActivationTest shape (scales n) z (rates n) (activationFrozenStage scales rates z shape a n) a)

/-- Exceptional-site membership is local in the original input records
within 1100h, before any history is conditioned upon. -/
theorem activationBadSites_mem_congr_near (scales : ℕ → ℕ) (rates : ℕ → ℝ) (z : ℝ)
    (hpos : ∀ n, 1 ≤ scales n) (hscale : ∀ n, 2 * scales n ≤ scales (n + 1))
    (shape shape' : CellIndex d → Star d) (a a' : CellIndex d → Bool) (n : ℕ) (x : CellIndex d)
    (hlocal : ∀ y, cellDist x y ≤ 1100 * scales n → shape y = shape' y ∧ a y = a' y) :
    x ∈ activationBadSites scales rates z shape a n ↔
      x ∈ activationBadSites scales rates z shape' a' n := by
  classical
  let F := activationFrozenStage scales rates z shape a n
  let F' := activationFrozenStage scales rates z shape' a' n
  have htests (Q : ℕ × Site d) (hQ : x ∈ scaleChildBox (scales n) Q) :
      failedActivationTest shape (scales n) z (rates n) F a Q ↔
        failedActivationTest shape' (scales n) z (rates n) F' a' Q := by
    apply failedActivationTest_congr
    intro y hy
    have hxy := scaleChildBox_diameter _ (hpos n) Q hQ hy
    obtain ⟨hshape, hs⟩ := hlocal y (by omega)
    refine ⟨hshape, ?_⟩
    have hF : y ∈ F ↔ y ∈ F' := by
      apply activationFrozenStage_mem_congr_near scales rates z hpos hscale shape shape' a a' n y
      intro w hw
      have ht := cellDist_triangle x y w
      exact hlocal w (by omega)
    by_cases hyF : y ∈ F <;> simp [frozenRecord, hyF, ← hF, hs]
  constructor <;> rintro ⟨Q, hQ, hf⟩
  · exact ⟨Q, hQ, (htests Q hQ).mp hf⟩
  · exact ⟨Q, hQ, (htests Q hQ).mpr hf⟩

end QuantumPercolation
