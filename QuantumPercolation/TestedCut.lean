import QuantumPercolation.FieldResponse

/-! A child test after the boundary activations have been switched off. -/

namespace QuantumPercolation
open Matrix Finite
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K R : Matrix ι ι ℝ} {a v f φ : ι → ℝ}
  {d : ι → ι → ℕ} {S F O A : Set ι} {x : ι} {Γ b m r H Z C t : ℝ}

structure TestedCut (d : ι → ι → ℕ) (K R : Matrix ι ι ℝ) (S F O A : Set ι)
    (a : ι → ℝ) (x : ι) (Γ t b m H : ℝ) : Prop where
  center : x ∈ S
  ball : ∀ j ∉ S, K x j = 0
  free : ∀ i ∉ S, ∀ j ∈ S, K i j ≠ 0 → i ∉ F
  far : ∀ i ∈ S, ∀ j ∉ S, K i j ≠ 0 → H ≤ d x j
  triangle : ∀ i j k, d i k ≤ d i j + d j k
  self : d x x = 0
  near : ∀ i j, K i j ≠ 0 → d i j ≤ 1
  nonneg : ∀ i j, 0 ≤ K i j
  rows : ∀ i, ∑ j, K i j ≤ Γ
  act : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1
  occupied : ∀ i ∈ O, cutActivation S F a i = 1
  inv : IsProjectedInverse (commonSpace K O A)
    (t • (1 : Matrix ι ι ℝ) - weightedGram K (cutActivation S F a)) R
  bound : ∀ i j, |R i j| ≤ Real.exp (b - m*d i j)

def responseCost (N : ℕ) (Γ b m r H : ℝ) :=
  N * Γ^2 * Real.exp (b + 2*m - (m-r)*H)

theorem TestedCut.symmetric (h : TestedCut d K R S F O A a x Γ t b m H)
    (hΓ : 1 ≤ Γ) (hr : r ≤ m) (hr₀ : 0 ≤ r) (hz : 0 ≤ Z)
    (hp : ∀ i, φ x - φ i ≤ d x i)
    (hw : ∀ i ∈ S, ∀ j ∉ S, K i j ≠ 0 → Real.exp (r*φ j) * |Real.sqrt (a j) * v j| ≤ Z)
    (hv : WithLp.toLp 2 (S.indicator v) ∈ (commonSpace K O A)ᗮ)
    (he : ∀ i ∈ S, ((t • (1 : Matrix ι ι ℝ) - weightedGram K a) *ᵥ v) i = 0) :
    Real.exp (r*φ x) * |v x| ≤ responseCost (Fintype.card ι) Γ b m r H * Z := by
  have hg : 0 ≤ Γ := by linarith
  rw [cut_symmetric h.center h.free h.inv hv he]
  refine (cut_response hg h.nonneg h.rows (hr₀.trans hr) hr hr₀ le_rfl hz h.triangle
    h.near hp h.bound (cut_activation_mem h.act) (fun _ _ => by simp)
    (fun i hi j hj hn => ⟨h.far i hi j hj hn,hw i hi j hj hn⟩) (by rw [h.self]; decide)).trans ?_
  rw [mul_zero,zero_add]
  unfold responseCost
  have hle : Γ ≤ Γ^2 := by nlinarith
  calc
    _ = (Fintype.card ι : ℝ) * Γ * Real.exp (b + 2*m - (m-r)*H) * Z := by ring
    _ ≤ _ := by gcongr

def forcingCost (N : ℕ) (Γ b : ℝ) := 1 + Γ*N*Real.exp b

theorem TestedCut.field (h : TestedCut d K R S F O A a x Γ t b m H)
    (hΓ : 1 ≤ Γ) (ht : 1 ≤ t) (hr : r ≤ m) (hr₀ : 0 ≤ r) (hz : 0 ≤ Z) (hc : 0 ≤ C)
    (hp : ∀ i, φ x - φ i ≤ d x i)
    (hf : ∀ i ∈ S, Real.exp (r*φ x) * |f i| ≤ C)
    (hw : ∀ i ∈ S, ∀ j ∉ S, K i j ≠ 0 → Real.exp (r*φ j) * |a j * v j| ≤ Z)
    (hv : x ∈ A ∨ WithLp.toLp 2 (S.indicator ((Real.sqrt ∘ a)*v)) ∈ (commonSpace K O A)ᗮ)
    (he : ∀ i ∈ S, t * v i = f i + (K *ᵥ (a*v)) i) :
    Real.exp (r*φ x) * |v x| ≤ forcingCost (Fintype.card ι) Γ b * C +
      responseCost (Fintype.card ι) Γ b m r H * Z := by
  have hg : 0 ≤ Γ := by linarith
  have heq := cut_field h.center h.free h.inv hv (fun i => (h.act i).1) h.occupied he
  conv at heq => rhs; lhs; rw [cut_source_center h.center h.ball]
  have hb (i : ι) (hi : K x i ≠ 0) :=
    cut_response (w := a*v) (S := S) (a := cutActivation S F a) hg h.nonneg h.rows
      (hr₀.trans hr) hr hr₀ hc hz h.triangle h.near hp h.bound (cut_activation_mem h.act)
      hf (fun j hj k hk hn => ⟨h.far j hj k hk hn,hw j hj k hk hn⟩) (h.near x i hi)
  refine (field_response (h.nonneg x) (h.rows x) (cut_activation_mem h.act) ht
    (Real.exp_pos _).le ?_ (hf x h.center) heq hb).trans ?_
  · positivity
  · unfold forcingCost responseCost
    exact le_of_eq (by ring)

end
end QuantumPercolation
