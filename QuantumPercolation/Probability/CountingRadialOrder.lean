import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin

/-! Deterministic ordering of the actual finite strip by radius, with
a fixed tie-breaking enumeration. -/

namespace QuantumPercolation

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem exists_radial_order (strip : Finset ι) (r : ι → ℕ) :
    ∃ order : Fin strip.card ≃ strip, Monotone (fun i => r (order i).val) := by
  classical
  let e : strip ≃ Fin strip.card := (Fintype.equivFin strip).trans
    (finCongr (Fintype.card_coe strip))
  let key (i : strip) := r i.val * (strip.card + 1) + (e i).val
  have hkey (i j : strip) (h : r i.val < r j.val) : key i < key j := by
    have hm := Nat.mul_le_mul_right (strip.card + 1) h
    rw [Nat.succ_mul] at hm
    have := (e i).isLt
    unfold key
    omega
  have hinj : Function.Injective key := by
    intro i j h
    have hr : r i.val = r j.val := by
      by_contra he
      rcases lt_or_gt_of_ne he with he | he
      · exact (hkey i j he).ne h
      · exact (hkey j i he).ne h.symm
    apply e.injective
    apply Fin.ext
    unfold key at h
    rw [hr] at h
    omega
  let emb : strip ↪ ℕ := ⟨key, hinj⟩
  let keys := Finset.univ.map emb
  have hcard : keys.card = strip.card := by simp [keys]
  let f : strip → keys := fun i => ⟨emb i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
    intro k
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp k.property
    exact ⟨i, Subtype.ext hi⟩
  let q := Equiv.ofBijective f hf
  let order := (keys.orderIsoOfFin hcard).toEquiv.trans q.symm
  refine ⟨order, ?_⟩
  intro i j hij
  have hle := (keys.orderIsoOfFin hcard).monotone hij
  have he (i : Fin strip.card) : key (order i) = (keys.orderIsoOfFin hcard i).val :=
    congrArg Subtype.val (q.apply_symm_apply (keys.orderIsoOfFin hcard i))
  by_contra! hh
  exact (hkey (order j) (order i) hh).not_ge (by rwa [he i, he j])

/-- The number of sites strictly below a deterministic radius is
the first index of the next layer in any nondecreasing enumeration. -/
def radialPrefixLength {n : ℕ} (radius : Fin n → ℕ) (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => radius i < b)).card

theorem radialPrefixLength_le {n : ℕ} (radius : Fin n → ℕ) (b : ℕ) :
    radialPrefixLength radius b ≤ n := by
  unfold radialPrefixLength
  simpa using (Finset.card_filter_le (s := Finset.univ) (fun i : Fin n => radius i < b))

theorem lt_radialPrefixLength_iff {n : ℕ} (radius : Fin n → ℕ) (hr : Monotone radius)
    (b : ℕ) (i : Fin n) :
    i.val < radialPrefixLength radius b ↔ radius i < b := by
  constructor
  · intro hi
    by_contra! hn
    have hsub : Finset.univ.filter (fun j : Fin n => radius j < b) ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hle
      exact (Finset.mem_filter.mp hj).2.not_ge (hn.trans (hr hle))
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    exact hi.not_ge h
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin n => radius j < b) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr (Finset.mem_Iic.mp hj)).trans_lt hi⟩
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    exact h

end QuantumPercolation
