import QuantumPercolation.Component
import QuantumPercolation.Probability.BernoulliBond

/-! Open paths, connection and infinite-cluster events in the unoriented bond space. -/
namespace QuantumPercolation
open MeasureTheory LatticeProb Set
variable {d : ℕ}

theorem measurable_open_adj (x y : Site d) :
    MeasurableSet {ω : Config d | (openGraph ω).Adj x y} := by
  change MeasurableSet {ω : Config d | ∃ i : Fin d,
    (y = x + LatticeProb.unit i ∧ ω (x,i) = true) ∨
      (x = y + LatticeProb.unit i ∧ ω (y,i) = true)}
  rw [setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  rw [setOf_or,setOf_and,setOf_and]
  have hm (e : Bond d) : MeasurableSet {ω : Config d | ω e = true} :=
    (show Measurable (fun ω : Config d => ω e) from measurable_pi_apply e)
      (measurableSet_singleton true)
  exact ((MeasurableSet.const _).inter (hm (x,i))).union ((MeasurableSet.const _).inter (hm (y,i)))

theorem measurable_walk_length (n : ℕ) (x y : Site d) :
    MeasurableSet {ω : Config d | ∃ p : (openGraph ω).Walk x y, p.length = n} := by
  induction n generalizing x with
  | zero =>
    have he : {ω : Config d | ∃ p : (openGraph ω).Walk x y, p.length = 0} =
        { _ω : Config d | x = y} := by
      ext ω
      constructor
      · rintro ⟨p,hp⟩
        cases p <;> simp_all
      · rintro (rfl : x = y)
        exact ⟨.nil,rfl⟩
    rw [he]
    exact MeasurableSet.const _
  | succ n ih =>
    have he : {ω : Config d | ∃ p : (openGraph ω).Walk x y, p.length = n+1} =
        ⋃ z : Site d, {ω | (openGraph ω).Adj x z} ∩
          {ω | ∃ p : (openGraph ω).Walk z y, p.length = n} := by
      ext ω
      rw [mem_iUnion]
      constructor
      · rintro ⟨p,hp⟩
        cases p with
        | nil => simp at hp
        | cons e q => exact ⟨_,e,q,Nat.succ.inj hp⟩
      · rintro ⟨z,hz,p,hp⟩
        exact ⟨.cons hz p,congrArg Nat.succ hp⟩
    rw [he]
    exact MeasurableSet.iUnion fun z => (measurable_open_adj x z).inter (ih z)

theorem measurable_connected (x y : Site d) :
    MeasurableSet {ω : Config d | y ∈ cluster ω x} := by
  have he : {ω : Config d | y ∈ cluster ω x} =
      ⋃ n : ℕ, {ω | ∃ p : (openGraph ω).Walk x y, p.length = n} := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun ⟨p⟩ => ⟨_,p,rfl⟩,fun ⟨_,p,_⟩ => ⟨p⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => measurable_walk_length n x y

theorem measurable_infinite_cluster (x : Site d) :
    MeasurableSet {ω : Config d | (cluster ω x).Infinite} := by
  classical
  have he : {ω : Config d | (cluster ω x).Infinite} =
      ⋂ S : Finset (Site d), ⋃ y : Site d, {ω | y ∈ cluster ω x} ∩ {_ω | y ∉ S} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion,mem_inter_iff]
    constructor
    · intro h S
      by_contra! hn
      exact h (S.finite_toSet.subset hn)
    · intro h hf
      obtain ⟨y,hy,hn⟩ := h hf.toFinset
      exact hn (hf.mem_toFinset.mpr hy)
  rw [he]
  exact MeasurableSet.iInter fun S => MeasurableSet.iUnion fun y =>
    (measurable_connected x y).inter (MeasurableSet.const _)

end QuantumPercolation
