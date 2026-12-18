import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue

/-! Testing intersections of two closed polynomial superlevel sets, §3.1. -/

namespace QuantumPercolation
open Polynomial Set

noncomputable def testPoints (a : ℝ) (p : ℝ[X]) : Finset ℝ :=
  insert a p.roots.toFinset

def polynomialBad (a b : ℝ) (p : ℝ[X]) := {t ∈ Icc a b | 0 ≤ p.eval t}

theorem card_testPoints (a : ℝ) (p : ℝ[X]) :
    (testPoints a p).card ≤ p.natDegree + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Multiset.toFinset_card_le _ |>.trans p.card_roots') _)

theorem polynomialBad_closed (a b : ℝ) (p : ℝ[X]) : IsClosed (polynomialBad a b p) :=
  isClosed_Icc.inter (isClosed_le continuous_const p.continuous)

theorem bad_left_segment {a b z : ℝ} {p : ℝ[X]} (hz : z ∈ polynomialBad a b p) :
    ∃ r ∈ testPoints a p, r ≤ z ∧ Icc r z ⊆ polynomialBad a b p := by
  let t := (testPoints a p).filter (· ≤ z)
  have hat : a ∈ t := Finset.mem_filter.mpr ⟨by simp [testPoints], hz.1.1⟩
  have ht : t.Nonempty := ⟨_, hat⟩
  let r := t.max' ht
  have hr : r ∈ t := t.max'_mem ht
  have har : a ≤ r := t.le_max' _ hat
  obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hr
  refine ⟨r, hm, hle, ?_⟩
  rintro x ⟨hrx,hxz⟩
  refine ⟨⟨har.trans hrx, hxz.trans hz.1.2⟩, ?_⟩
  by_contra! hn
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hxz p.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (p.eval x) (p.eval z) from ⟨hn.le,hz.2⟩)
  have hxy : x < y := hy.1.lt_of_ne (by intro h; subst y; exact hn.ne hy0)
  have hp : p ≠ 0 := by intro e; simp [e] at hn
  have hyt : y ∈ t := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hy0)), hy.2⟩
  exact (hrx.trans_lt hxy).not_ge (t.le_max' y hyt)

theorem bad_intersection_test {a b : ℝ} {p q : ℝ[X]}
    (h : (polynomialBad a b p ∩ polynomialBad a b q).Nonempty) :
    (∃ r ∈ testPoints a p, r ∈ polynomialBad a b q) ∨
    (∃ r ∈ testPoints a q, r ∈ polynomialBad a b p) := by
  obtain ⟨z,hp,hq⟩ := h
  obtain ⟨r,hr,hrz,hrp⟩ := bad_left_segment hp
  obtain ⟨s,hs,hsz,hsq⟩ := bad_left_segment hq
  rcases le_total s r with hle | hle
  · exact Or.inl ⟨r,hr,hsq ⟨hle,hrz⟩⟩
  · exact Or.inr ⟨s,hs,hrp ⟨hle,hsz⟩⟩

end QuantumPercolation
