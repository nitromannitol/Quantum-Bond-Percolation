import QuantumPercolation.CubeRecurrence
import QuantumPercolation.Finite.ChemicalLastExit

/-! Antal–Pisztora X2 at the origin, including the zero-probability convention. -/
namespace QuantumPercolation
open MeasureTheory Filter LatticeProb Set
noncomputable section
variable {d : ℕ} {p : unitInterval}

def latticeOne (x : Site d) := ∑ i, (x i).natAbs

theorem latticeOne_bounds (x y : Site d) :
    latticeDist x y ≤ latticeOne (y-x) ∧ latticeOne (y-x) ≤ d * latticeDist x y := by
  have he : latticeOne (y-x) = ∑ i, (x i - y i).natAbs := by
    unfold latticeOne
    exact Finset.sum_congr rfl (fun i _ => by rw [Pi.sub_apply,← neg_sub (x i),Int.natAbs_neg])
  rw [he]
  constructor
  · exact Finset.sup_le fun i hi => Finset.single_le_sum (f := fun j => (x j-y j).natAbs) (fun _ _ => Nat.zero_le _) hi
  · calc
      _ ≤ ∑ _i : Fin d, latticeDist x y :=
        Finset.sum_le_sum fun i hi => Finset.le_sup (f := fun j => (x j-y j).natAbs) hi
      _ = _ := by simp

def detour (x y : Site d) (r : ℝ) : Set (Config d) :=
  {ω | y ∈ cluster ω x ∧ r < chemicalDist ω x y}

theorem measurable_detour (x y : Site d) (r : ℝ) : MeasurableSet (detour x y r) := by
  have he : detour x y r = {ω : Config d | y ∈ cluster ω x} ∩
      ⋂ n : ℕ, {_ω | r < n} ∪ {ω | ∃ q : (openGraph ω).Walk x y, q.length = n}ᶜ := by
    ext ω
    simp only [detour,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_union,mem_compl_iff]
    refine and_congr_right fun (hy : (openGraph ω).Reachable x y) => ⟨?_,?_⟩
    · intro hr n
      apply or_iff_not_imp_right.mpr
      rintro hn
      obtain ⟨q,rfl⟩ := not_not.mp hn
      exact hr.trans_le (by exact_mod_cast SimpleGraph.dist_le q)
    · intro h
      exact (h _).resolve_right (not_not.mpr hy.exists_walk_length_eq_dist)
  rw [he]
  exact (measurable_connected x y).inter (MeasurableSet.iInter fun n =>
    (MeasurableSet.const _).union (measurable_walk_length n x y).compl)

def detourRate (p : unitInterval) (a : ℝ) (y : Site d) : EReal :=
  let q := (bondLaw d p).real (detour 0 y (a*latticeOne y))
  if q = 0 then ⊥ else ((Real.log q / latticeOne y : ℝ) : EReal)

/-- X2, Theorem 1.1 (1.3) of Antal and Pisztora. -/
def ChemicalInput (d : ℕ) (p : unitInterval) : Prop :=
  ∃ a : ℝ, 1 ≤ a ∧ limsup (detourRate (d := d) p a) (comap latticeOne atTop) < 0

theorem ChemicalInput.origin_bound (h : ChemicalInput d p) :
    ∃ a c : ℝ, 1 ≤ a ∧ 0 < c ∧ ∃ K : ℕ, ∀ y : Site d, K ≤ latticeOne y →
      (bondLaw d p).real (detour 0 y (a*latticeOne y)) ≤ Real.exp (-c*latticeOne y) := by
  obtain ⟨a,ha,hl⟩ := h
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hl
  have he := eventually_lt_of_limsup_lt hb
  obtain ⟨s,hs,hs'⟩ := he
  obtain ⟨k,hk⟩ := mem_atTop_sets.mp hs
  refine ⟨a,-b,ha,neg_pos.mpr (by exact_mod_cast hb'),max k 1,fun y hy => ?_⟩
  have hy' := hs' (show y ∈ latticeOne ⁻¹' s from hk _ ((le_max_left _ _).trans hy))
  let q := (bondLaw d p).real (detour 0 y (a*latticeOne y))
  change (if q = 0 then ⊥ else ((Real.log q / latticeOne y : ℝ) : EReal)) < b at hy'
  change q ≤ _
  by_cases hq : q = 0
  · rw [hq]
    exact (Real.exp_pos _).le
  rw [if_neg hq,EReal.coe_lt_coe_iff] at hy'
  have hpos : 0 < (latticeOne y:ℝ) := by exact_mod_cast (show 0 < latticeOne y by omega)
  rw [neg_neg,← Real.log_le_iff_le_exp (lt_of_le_of_ne measureReal_nonneg (Ne.symm hq))]
  exact ((div_lt_iff₀ hpos).mp hy').le

end
end QuantumPercolation
