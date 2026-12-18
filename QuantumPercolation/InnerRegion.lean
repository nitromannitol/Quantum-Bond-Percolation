import QuantumPercolation.Finite.CommonGeometry

/-! Cut around the center, retaining whole frozen components. -/

namespace QuantumPercolation
open Finite
variable {ι : Type*} {d : ι → ι → ℕ} {F : Set ι} {h r : ℕ} {x i j : ι}

def innerRegion (d : ι → ι → ℕ) (F : Set ι) (h : ℕ) (x : ι) : Set ι :=
  {i | 8*d x i < h ∨ i ∈ F ∧ ∃ j ∈ F, 8*d x j < h+8 ∧
    frozenLabel d F j = frozenLabel d F i}

theorem inner_closed (hi : i ∈ innerRegion d F h x) (hif : i ∈ F) (hjf : j ∈ F)
    (hij : d i j ≤ 2) : j ∈ innerRegion d F h x := by
  have he := frozenLabel_eq_of_dist_le_two hif hjf hij
  refine Or.inr ⟨hjf,?_⟩
  rcases hi with h₀|⟨_,k,hk,hd,hl⟩
  · exact ⟨i,hif,by omega,he⟩
  · exact ⟨k,hk,hd,hl.trans he⟩

theorem inner_near (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (hi : i ∈ innerRegion d F h x) (hj : j ∉ innerRegion d F h x)
    (hij : d i j ≤ 1) : j ∉ F ∧ h ≤ 8*d x j := by
  have hb : ¬8*d x j < h := fun h => hj (Or.inl h)
  refine ⟨fun hf => hj ?_,by omega⟩
  rcases hi with h₀|⟨hi,hq⟩
  · exact Or.inr ⟨hf,j,hf,by have := tri x i j; omega,rfl⟩
  · exact inner_closed (Or.inr ⟨hi,hq⟩) hi hf (by omega)

theorem inner_margin (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (diam : ∀ a ∈ F, ∀ b ∈ F, frozenLabel d F a = frozenLabel d F b → d a b ≤ r)
    (hs : 8*r+16 ≤ h) (hi : i ∈ innerRegion d F h x)
    (hij : d i j ≤ 1) : 4*d x j < h := by
  have := tri x i j
  rcases hi with h₀|⟨hi,k,hk,hd,hl⟩
  · omega
  · have h₁ := tri x k i
    have h₂ := diam k hk i hi hl
    omega

end QuantumPercolation
