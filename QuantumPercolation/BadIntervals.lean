import QuantumPercolation.BoxRate

/-! Explicit finite closed-interval representation, including isolated points and poles. -/
namespace QuantumPercolation
open Set Polynomial

theorem polynomialBad_intervals (a b : ℝ) (p : ℝ[X]) :
    ∃ (S : Finset ℝ) (right : ℝ → ℝ), S.card ≤ p.natDegree + 1 ∧
      (∀ x ∈ S, x ≤ right x) ∧ polynomialBad a b p = ⋃ x ∈ S, Icc x (right x) := by
  classical
  let B := polynomialBad a b p
  let S := (testPoints a p).filter (· ∈ B)
  let E := fun r => {z : ℝ | r ≤ z ∧ Icc r z ⊆ B}
  have hs (r) (hr : r ∈ S) : (E r).Nonempty :=
    ⟨r,le_rfl,by rw [Icc_self]; exact singleton_subset_iff.mpr (Finset.mem_filter.mp hr).2⟩
  have hb (r) : BddAbove (E r) := ⟨b,fun z hz => (hz.2 ⟨hz.1,le_rfl⟩).1.2⟩
  refine ⟨S,fun r => sSup (E r),(Finset.card_filter_le _ _).trans (card_testPoints a p),
    fun r hr => ?_,?_⟩
  · obtain ⟨z,hz⟩ := hs r hr
    exact hz.1.trans (le_csSup (hb r) hz)
  ext z
  constructor
  · intro hz
    obtain ⟨r,hr,hle,hseg⟩ := bad_left_segment hz
    exact mem_iUnion₂.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hseg ⟨le_rfl,hle⟩⟩,hle,
      le_csSup (hb r) (show z ∈ E r from ⟨hle,hseg⟩)⟩
  · intro hz
    obtain ⟨r,hr,hle,hend⟩ := mem_iUnion₂.mp hz
    rcases hend.eq_or_lt with he|ht
    · rw [he]
      exact (closure_minimal (show E r ⊆ B from fun y hy => hy.2 ⟨hy.1,le_rfl⟩)
        (polynomialBad_closed a b p)) (csSup_mem_closure (hs r hr) (hb r))
    obtain ⟨y,hy,hzy⟩ := exists_lt_of_lt_csSup (hs r hr) ht
    exact hy.2 ⟨hle,hzy.le⟩

theorem badBox_intervals {d : ℕ} (hd : 0 < d) (ω : Config d) (x : CellIndex d)
    (a b m : ℝ) {s : ℕ} (hs : 0 < s) :
    ∃ (S : Finset ℝ) (right : ℝ → ℝ), S.card ≤ 2*(2^(d-1)*s^d)+1 ∧
      (∀ r ∈ S, r ≤ right r) ∧ badBox ω x a b m s = ⋃ r ∈ S, Icc r (right r) := by
  rw [badBox,dif_pos hs]
  obtain ⟨S,r,hc,hr,he⟩ := polynomialBad_intervals a b
    (boxPolynomial ω (centerBox x s) ⟨x,center_mem x hs⟩ (boxThreshold m s))
  refine ⟨S,r,hc.trans (Nat.add_le_add_right ?_ _),hr,he⟩
  refine (degree_boxPolynomial _ _ _ _).trans ?_
  rw [centerBox,card_cellBox _ _ hd]

end QuantumPercolation
