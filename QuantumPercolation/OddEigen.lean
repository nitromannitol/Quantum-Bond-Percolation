import QuantumPercolation.OddIntertwine
import QuantumPercolation.Finite.GeneralizedTruncate

/-! Odd restriction is injective on each low-energy eigenspace. -/
namespace QuantumPercolation
open LatticeProb Finite Module.End
variable {d : ℕ} {ω : Config d} {E : ℝ}

theorem edge_gap (h : E < 2*d) : 2*(d:ℂ) - (E:ℂ) ≠ 0 := by
  exact_mod_cast sub_ne_zero.mpr h.ne'

theorem oddPoint_restrict (u : Site d → ℂ) :
    oddPointExtension (u ∘ oddEmbedding d) = oddPart u := by
  funext x
  by_cases h : x ∈ Set.range (oddEmbedding d)
  · obtain ⟨i,rfl⟩ := h
    rw [oddPointExtension_apply,oddPart,if_pos (oddEmbedding_odd i)]
    rfl
  rw [oddPointExtension_zero _ h,oddPart,if_neg (mt (mem_range_oddEmbedding x).mpr h)]

theorem restrict_equation (h : E < 2*d) {u : Site d → ℂ}
    (hu : ∀ x, hamiltonian ω u x = (E:ℂ)*u x) (i : CellIndex d) :
    cellPointAction ω (u ∘ oddEmbedding d) i =
      (squaredEnergy d E:ℂ)*(u ∘ oddEmbedding d) i := by
  have hh := (odd_reduction ω ((solution_iff ω u E).mp hu) (edge_gap h)).1
  rw [cellPointAction,oddPoint_restrict,hh,oddPart,if_pos (siteOfCell i).property,squaredEnergy]
  push_cast
  rfl

theorem eigen_pointwise {u : Waves (Site d)} :
    u ∈ eigenspace (H ω).toLinearMap (E:ℂ) ↔
      ∀ x, hamiltonian ω u x = (E:ℂ)*u x := by
  rw [mem_eigenspace_iff]
  constructor
  · intro h x
    rw [← H_apply]
    exact congrArg (fun v : Waves (Site d) => v x) h
  intro h
  apply lp.ext
  funext x
  exact (H_apply ω u x).trans (h x)

theorem collect_mem_eigenspace (h : E < 2*d) {u : Waves (Site d)}
    (hu : u ∈ eigenspace (H ω).toLinearMap (E:ℂ)) :
    collectSites (oddEmbedding d) u ∈
      eigenspace (cellOperator ω).toLinearMap (squaredEnergy d E:ℂ) := by
  apply mem_eigenspace_iff.mpr
  apply lp.ext
  funext i
  exact (cellPointAction_eq_operator ω _ i).symm.trans
    (restrict_equation h (eigen_pointwise.mp hu) i)

theorem finite_lattice_eigenspace (h : E < 2*d)
    (hf : FiniteDimensional ℂ (eigenspace (cellOperator ω).toLinearMap (squaredEnergy d E:ℂ))) :
    FiniteDimensional ℂ (eigenspace (H ω).toLinearMap (E:ℂ)) := by
  let A := (collectSites (oddEmbedding d)).toLinearMap
  let V := eigenspace (H ω).toLinearMap (E:ℂ)
  let W := eigenspace (cellOperator ω).toLinearMap (squaredEnergy d E:ℂ)
  let f : V →ₗ[ℂ] W := (A.domRestrict V).codRestrict W fun u => collect_mem_eigenspace h u.property
  apply FiniteDimensional.of_injective f
  intro u v he
  apply Subtype.ext
  apply lp.ext
  refine solution_ext ω (edge_gap h) (eigen_pointwise.mp u.property)
    (eigen_pointwise.mp v.property) ?_
  intro x
  obtain ⟨i,rfl⟩ := (cellEquiv d).surjective x
  exact congrArg (fun w : W => w.val i) he

end QuantumPercolation
