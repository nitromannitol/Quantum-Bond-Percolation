import QuantumPercolation.CellBoxes
import QuantumPercolation.Probability.ConditionalReadiness
import QuantumPercolation.Probability.CountingLargeScales

/-! Concrete cell-box counts supporting the readiness bound of Section 4.4. -/

open LatticeProb MeasureTheory

namespace QuantumPercolation

variable {d : ℕ}

/-- All lower corners of side-u boxes that contain x. -/
noncomputable def childOrigins (x : CellIndex d) (u : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun i => Finset.Ioc (x.1 i - (u : ℤ)) (x.1 i))

theorem mem_childOrigins (x : CellIndex d) (u : ℕ) (a : Site d) :
    a ∈ childOrigins x u ↔ x ∈ cellBox a u := by
  simp only [childOrigins, Fintype.mem_piFinset, Finset.mem_Ioc, mem_cellBox]
  exact forall_congr' fun i => by omega

theorem card_childOrigins (x : CellIndex d) (u : ℕ) : (childOrigins x u).card = u ^ d := by
  simp [childOrigins, Int.card_Ioc]

/-- The exact finite list of child box parameters whose boxes contain x. -/
noncomputable def childTestsAt (x : CellIndex d) (h : ℕ) : Finset (ℕ × Site d) :=
  (Finset.Icc h (100 * h)).biUnion
    (fun u => (childOrigins x u).image (fun a => (u, a)))

theorem mem_childTestsAt (x : CellIndex d) (h : ℕ) (u : ℕ) (a : Site d) :
    (u, a) ∈ childTestsAt x h ↔ h ≤ u ∧ u ≤ 100 * h ∧ x ∈ cellBox a u := by
  simp [childTestsAt, mem_childOrigins, and_assoc]

theorem card_childTestsAt_le (x : CellIndex d) {h : ℕ} (hh : 1 ≤ h) :
    (childTestsAt x h).card ≤ (100 * h) ^ (d + 1) := by
  calc
    _ ≤ ∑ u ∈ Finset.Icc h (100 * h), ((childOrigins x u).image (fun a => (u, a))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.Icc h (100 * h), (100 * h) ^ d := by
      apply Finset.sum_le_sum
      intro u hu
      exact (Finset.card_image_le.trans_eq (card_childOrigins x u)).trans
        (Nat.pow_le_pow_left (Finset.mem_Icc.mp hu).2 _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      calc
        _ ≤ (100 * h) * (100 * h)^d := Nat.mul_le_mul_right _
          (show 100 * h + 1 - h ≤ 100 * h by omega)
        _ = _ := by rw [pow_succ, mul_comm]

/-- The packing of Section 4.4 removes at most `ρ=h^(d+1)` sites at each choice
when the fixed-dimensional scale is large enough. -/
theorem cellBall_3000h_card_le (x : CellIndex d) (hd : 0 < d) {h : ℕ}
    (hh : 1 ≤ h) (hlarge : 2 ^ (d - 1) * 6001 ^ d ≤ h) :
    (cellBall x (3000 * h)).card ≤ h ^ (d + 1) := by
  rw [card_cellBall x (3000 * h) hd (by omega)]
  calc
    _ ≤ 2 ^ (d - 1) * (6001 * h) ^ d := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)
    _ = (2 ^ (d - 1) * 6001 ^ d) * h ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by rw [pow_succ, mul_comm (h ^ d) h]; exact Nat.mul_le_mul_right _ hlarge

/-- Separated sites have disjoint dependence neighborhoods of radius
1100h. Thus the corresponding membership tests factor before any
freezing history is conditioned upon. -/
theorem cellBall_1100h_disjoint {x y : CellIndex d} {h : ℕ} (hh : 1 ≤ h)
    (hxy : 3000 * h < cellDist x y) :
    Disjoint (cellBall x (1100 * h)) (cellBall y (1100 * h)) := by
  rw [Finset.disjoint_left]
  intro z hx hy
  have hx' := (mem_cellBall (by omega : 1 ≤ 1100 * h)).mp hx
  have hy' := (mem_cellBall (by omega : 1 ≤ 1100 * h)).mp hy
  have ht := cellDist_triangle x z y
  rw [cellDist_comm z y] at ht
  omega

/-- The concentration bound of Section 4.4 for the number of sites in the full
parent neighborhood that belong to failed child boxes, once local
membership has been expressed as a test of the 1100h block. -/
theorem measureReal_cell_nonready_le {γ : Type*} [MeasurableSpace γ]
    (law : CellIndex d → Measure γ) [∀ i, IsProbabilityMeasure (law i)]
    (hd : 0 < d) {h : ℕ} (hh : 1 ≤ h) (hlarge : 2 ^ (d - 1) * 6001 ^ d ≤ h)
    (parentPlus : Finset (CellIndex d))
    (badSite : ∀ x : CellIndex d, Set (cellBall x (1100 * h) → γ))
    (hmeas : ∀ x, MeasurableSet (badSite x))
    {pbad : ℝ} (hpbad : 0 ≤ pbad)
    (hprob : ∀ x ∈ parentPlus,
      (Measure.infinitePi law).real {w | (cellBall x (1100 * h)).restrict w ∈ badSite x} ≤ pbad)
    {stretchL : ℝ} (hscale : stretchL ≤ 2 * (((h ^ (d + 1)) ^ 15 : ℕ) : ℝ))
    (hbase : (parentPlus.card : ℝ) * pbad ≤ Real.exp (-4)) :
    (Measure.infinitePi law).real {w | ∃ failed : Finset (CellIndex d),
      (∀ x, x ∈ failed ↔ x ∈ parentPlus ∧ (cellBall x (1100 * h)).restrict w ∈ badSite x) ∧
        (h ^ (d + 1)) ^ 16 < failed.card} ≤ Real.exp (-stretchL) / 2 := by
  classical
  let ρ := h ^ (d + 1)
  let near := fun x y : CellIndex d => cellDist x y ≤ 3000 * h
  have hball (x : CellIndex d) (_hx : x ∈ parentPlus) :
      (parentPlus.filter (near x)).card ≤ ρ := by
    refine (Finset.card_le_card (t := cellBall x (3000 * h)) ?_).trans
      (cellBall_3000h_card_le x hd hh hlarge)
    exact fun y hy => (mem_cellBall (by omega : 1 ≤ 3000 * h)).mpr (Finset.mem_filter.mp hy).2
  have hpacked := measureReal_nonready_le law parentPlus near
    (fun x => by simp [near]) (fun {x y} h => by simpa [near, cellDist_comm y x] using h)
    (B := ρ) (k := ρ ^ 15) (pow_pos (by omega : 0 < h) _) hball
    (fun x => cellBall x (1100 * h)) badSite hmeas
    (fun _ _ _ _ hn => cellBall_1100h_disjoint hh (lt_of_not_ge hn)) hpbad hprob
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hpacked.trans ?_)
  · rintro w ⟨failed, heq, hmany⟩
    have he : failed = localExceptional parentPlus (fun x => cellBall x (1100 * h)) badSite w := by
      ext x
      simp only [heq x, localExceptional, Finset.mem_filter]
    change ρ * ρ ^ 15 ≤ (localExceptional parentPlus (fun x => cellBall x (1100 * h)) badSite w).card
    rw [← he, mul_comm, ← pow_succ]
    exact hmany.le
  · exact readiness_scale_bound (mul_nonneg (Nat.cast_nonneg _) hpbad) hbase
      (pow_pos (pow_pos (by omega : 0 < h) _) _) hscale

end QuantumPercolation
