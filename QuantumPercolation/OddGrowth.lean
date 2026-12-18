import QuantumPercolation.EdgeEvent
import QuantumPercolation.OddEigen

/-! Odd restriction of polynomially bounded solutions and recovery at neighboring sites. -/
namespace QuantumPercolation
open LatticeProb Finite
variable {d : ℕ}

def PolynomialGrowth (u : Site d → ℂ) : Prop :=
  ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧ ∀ x, ‖u x‖ ≤ C * (1+(latticeDist x 0:ℝ))^n

theorem waves_polynomial (u : Waves (Site d)) : PolynomialGrowth u := by
  refine ⟨‖u‖+1,0,by positivity,fun x => ?_⟩
  rw [pow_zero,mul_one]
  exact (lp.norm_apply_le_norm (by norm_num) u x).trans (le_add_of_nonneg_right zero_le_one)

theorem polynomial_odd {u : Site d → ℂ} (hu : PolynomialGrowth u) (i : CellIndex d) :
    CellPolynomialBounded (u ∘ oddEmbedding d) := by
  obtain ⟨C,n,hC,h⟩ := hu
  let a := latticeDist (oddEmbedding d i) 0
  refine ⟨i,C*(2+(a:ℝ))^n,n,by positivity,fun j => (h _).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  have h' := latticeDist_triangle (oddEmbedding d j) (oddEmbedding d i) 0
  have h₁ : latticeDist (oddEmbedding d j) (oddEmbedding d i) ≤ 2*cellDist i j+1 := by
    rw [latticeDist_comm]
    exact latticeDist_siteOfCell i j
  have hh : latticeDist (oddEmbedding d j) 0 ≤ 2*cellDist i j+1+a :=
    h'.trans (Nat.add_le_add_right h₁ _)
  have hh' : (latticeDist (oddEmbedding d j) 0:ℝ) ≤ 2*cellDist i j+1+a := by exact_mod_cast hh
  gcongr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a)
    (Nat.cast_nonneg (α := ℝ) (cellDist i j))]

theorem recover_decay {u : Site d → ℂ} (ω : Config d) {c : ℂ}
    (he : reconstruct ω c (oddPart u) = u)
    {i : CellIndex d} {C m : ℝ} (hC : 0 < C) (hm : 0 < m)
    (h : ∀ j, ‖u (oddEmbedding d j)‖ ≤ C * Real.exp (-(m/64)*cellDist i j)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, ‖u x‖ ≤ A * Real.exp (-(m/128)*latticeDist x 0) := by
  let a := latticeDist (oddEmbedding d i) 0
  let B := C * Real.exp ((m/128)*(2+a))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(1+‖c⁻¹‖*(2*d))*B,by positivity,fun x => ?_⟩
  let r := B * Real.exp (-(m/128)*latticeDist x 0)
  have hr : 0 ≤ r := by unfold r; positivity
  have hh (y) (hy : y ∈ incidentSites x) : ‖oddPart u y‖ ≤ r := by
    by_cases ho : IsOddSite y
    · rw [oddPart,if_pos ho]
      obtain ⟨j,rfl⟩ := (mem_range_oddEmbedding y).mpr ho
      have h₁ := incident_dist hy
      have h₂ : latticeDist (oddEmbedding d j) (oddEmbedding d i) ≤ 2 * cellDist i j + 1 := by
        rw [latticeDist_comm]
        exact latticeDist_siteOfCell i j
      have h₃ := latticeDist_triangle x (oddEmbedding d j) 0
      have h₄ := latticeDist_triangle (oddEmbedding d j) (oddEmbedding d i) 0
      have ht : (latticeDist x 0:ℝ) ≤ 2*cellDist i j + 2 + a := by
        exact_mod_cast (show latticeDist x 0 ≤ 2*cellDist i j+2+a by unfold a; omega)
      unfold r B
      rw [mul_assoc,← Real.exp_add]
      exact (h j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le)
    rw [oddPart,if_neg ho,norm_zero]
    exact hr
  have ha := norm_adjacency_incident ω hr (fun y hy _ => hh y hy)
  conv_lhs => rw [← he]
  rw [reconstruct,Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (hh x (Finset.mem_insert_self _ _))
    (mul_le_mul_of_nonneg_left ha (norm_nonneg _))).trans ?_
  unfold r
  exact le_of_eq (by ring)

end QuantumPercolation
