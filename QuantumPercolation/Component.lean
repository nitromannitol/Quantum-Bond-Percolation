import QuantumPercolation.Operator

/-! Open components and the fixed-diagonal compression in §1.2. -/

namespace QuantumPercolation
open LatticeProb ContinuousLinearMap
noncomputable section
variable {d : ℕ} (ω : Config d)

def openGraph : SimpleGraph (Site d) where
  Adj x y := ∃ i, (y = x + unit i ∧ ω (x,i) = true) ∨ (x = y + unit i ∧ ω (y,i) = true)
  symm := ⟨fun _ _ h => h.imp fun _ hi => hi.symm⟩
  loopless := ⟨fun x h => (lattice d).loopless.irrefl x
    (h.imp fun _ hi => hi.imp And.left And.left)⟩

def cluster (a : Site d) : Set (Site d) := {x | (openGraph ω).Reachable a x}

def chemicalDist (x y : Site d) : ℕ := (openGraph ω).dist x y

theorem mem_cluster_self (a : Site d) : a ∈ cluster ω a :=
  SimpleGraph.Reachable.refl _

theorem cluster_eq_of_mem {a x : Site d} (hx : x ∈ cluster ω a) :
    cluster ω x = cluster ω a := by
  change (openGraph ω).Reachable a x at hx
  exact Set.ext fun _ => ⟨fun h => hx.trans h, fun h => hx.symm.trans h⟩

def restrictTo (s : Set (Site d)) : Waves (Site d) →L[ℂ] Waves s :=
  maskedPull (Function.Embedding.subtype (· ∈ s)) (fun _ => true)

@[simp] theorem restrictTo_apply (s : Set (Site d)) (u : Waves (Site d)) (x : s) :
    restrictTo s u x = u x := rfl

theorem restrict_delta (s : Set (Site d)) (x : s) :
    restrictTo s (delta x.val) = delta x := by
  apply lp.ext
  funext y
  rw [restrictTo_apply]
  by_cases h : y = x
  · subst y
    simp [delta]
  · have h' : y.val ≠ x.val := fun e => h (Subtype.ext e)
    simp [delta, h, h']

theorem restrict_extend (s : Set (Site d)) (v : Waves s) :
    restrictTo s (adjoint (restrictTo s) v) = v := by
  apply lp.ext
  funext x
  rw [restrictTo_apply, ← inner_delta, adjoint_inner_right, restrict_delta, inner_delta]

theorem extend_outside (s : Set (Site d)) (v : Waves s) {x : Site d} (hx : x ∉ s) :
    adjoint (restrictTo s) v x = 0 := by
  have h : restrictTo s (delta x) = 0 := by
    apply lp.ext
    funext y
    rw [restrictTo_apply]
    have hy : y.val ≠ x := fun e => hx (e ▸ y.property)
    simp [delta, hy]
  rw [← inner_delta, adjoint_inner_right, h, inner_zero_left]

def compression (s : Set (Site d)) : Waves s →L[ℂ] Waves s :=
  (restrictTo s).comp ((H ω).comp (adjoint (restrictTo s)))

theorem compression_selfAdjoint (s : Set (Site d)) : IsSelfAdjoint (compression ω s) := by
  have h : adjoint (H ω) = H ω := H_selfAdjoint ω
  rw [IsSelfAdjoint, compression, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint, h]
  rfl

theorem H_congr_on_cluster {a : Site d} {u v : Waves (Site d)}
    (h : ∀ x ∈ cluster ω a, u x = v x) (x : Site d) (hx : x ∈ cluster ω a) :
    H ω u x = H ω v x := by
  rw [H_apply, H_apply, hamiltonian, hamiltonian, h x hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (openGraph ω).Reachable a x at hx
  congr 1
  · split
    · exact h _ (hx.trans (SimpleGraph.Adj.reachable ⟨i, Or.inl ⟨rfl, by assumption⟩⟩))
    · rfl
  · split
    · exact h _ (hx.trans (SimpleGraph.Adj.reachable
        ⟨i, Or.inr ⟨(sub_add_cancel _ _).symm, by assumption⟩⟩))
    · rfl

theorem component_intertwine (a : Site d) :
    (restrictTo (cluster ω a)).comp (H ω) =
      (compression ω (cluster ω a)).comp (restrictTo (cluster ω a)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext x
  apply H_congr_on_cluster ω _ x.val x.property
  intro y hy
  exact (congrArg (fun v : Waves (cluster ω a) => v ⟨y,hy⟩)
    (restrict_extend _ (restrictTo (cluster ω a) u))).symm

end
end QuantumPercolation
