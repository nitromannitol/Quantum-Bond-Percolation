import QuantumPercolation.StageBound
import QuantumPercolation.ScaleCoverage
import QuantumPercolation.Probability.ConditionalInitialReadiness

/-! Scale induction simultaneously for all deterministic chains, one target at a time. -/
namespace QuantumPercolation
open Finite Filter LatticeProb
variable {d : ℕ} {p : unitInterval}

theorem scalePower_two (hd : 2 ≤ d) : 2 ≤ scalePower d := by
  unfold scalePower
  nlinarith

def CountBound (d : ℕ) (p : unitInterval) (mstar : ℝ) (h : ℕ) : Prop :=
  ∀ (L : ℕ → ℕ) (m : ℕ → ℝ) (z : ℝ) (n : ℕ), L n = h →
    L (n+1) ≤ 2 * h ^ scalePower d → 2 ≤ z → mstar ≤ m n → m n ≤ 1 →
    (∀ j, 1 ≤ L j) → (∀ j, 2*L j ≤ L (j+1)) →
    (∀ (b : CellIndex d → Star d) a, diameterBound (activationFrozenStage L m z b a n) h) →
    ∀ s ∈ Finset.Icc (L (n+1)) (100*L (n+1)), ∀ c : Site d, ∀ t ∈ testWindow h z,
      Transcendental ℚ t → (cellActivationLaw d p).real (countFailure L m z n s c t) ≤
        Real.exp (-(3*((h^(d+1):ℕ):ℝ)^15))

def ScaleConclusion (d : ℕ) (p : unitInterval) (N : ℕ) : Prop :=
  ∀ L, ScaleChain N (scalePower d) L → ∀ z ∈ squaredWindow d N,
    let m := scaleRate L (initialRate d p)
    ∀ n, initialRate d p / 2 ≤ m n ∧ m n < 1 ∧
      (∀ (b : CellIndex d → Star d) a, diameterBound (activationFrozenStage L m z b a n) (L n)) ∧
      StageBound d p L m z n

theorem stage_induction (hd : 2 ≤ d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1)
    (hc : ∀ᶠ h : ℕ in atTop, CountBound d p (initialRate d p / 2) h) :
    ∀ᶠ N : ℕ in atTop, ScaleConclusion d p N := by
  have hd' : 0 < d := by omega
  have hα := scalePower_two hd
  obtain ⟨hm,hm',_⟩ := initialRate_bounds hd' hp hp'
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (hc.and (eventually_stage_bound hd hp (half_pos hm)))
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((eventually_ge_atTop (max 2 k)).and
    ((scaleRate_uniform hm hα).and ((eventually_frozen_diameters hd).and
      (eventually_activation_initial_uniform hd' hp hp'))))
  filter_upwards [eventually_ge_atTop ((2*j)^scalePower d + 1)] with N hN
  intro L hL z hz m
  obtain ⟨_,hlo,hhi,hjump⟩ := hL
  have hbase : j ≤ L 0 := by
    by_contra! h
    have hle : (2*L 0)^scalePower d ≤ (2*j)^scalePower d := by gcongr
    omega
  obtain ⟨h₀,hr,hf,hi⟩ := hj _ hbase
  have hl (i) := (hjump i).1
  have hmono : Monotone L := monotone_nat_of_le_succ fun i =>
    (Nat.le_self_pow (by omega : scalePower d ≠ 0) _).trans (hl i)
  have h₂ (i) := h₀.trans (hmono (Nat.zero_le i))
  have hpos : ∀ i, 1 ≤ L i := fun i => by have := h₂ i; omega
  have hg : ∀ i, 2*L i ≤ L (i+1) := by
    intro i
    have hh := h₂ i
    calc
      _ ≤ L i ^ 2 := by rw [sq]; gcongr; omega
      _ ≤ L i ^ scalePower d := Nat.pow_le_pow_right (hpos i) hα
      _ ≤ _ := hl i
  have hdiam := hf L rfl hl m z
  have hb : ∀ i, initialRate d p / 2 ≤ m i ∧ m i < 1 := fun i =>
    ⟨(hr L rfl hl i).1,(hr L rfl hl i).2.trans_lt hm'⟩
  intro n
  refine ⟨(hb n).1,(hb n).2,fun b a => hdiam b a n,?_⟩
  have hz' := two_le_of_mem_squaredWindow hd (by omega) hz
  induction n with
  | zero => exact hi N hhi L rfl m rfl z hz
  | succ n ih =>
    obtain ⟨hcount,hstep⟩ := hk (L n) (by have := h₂ n; omega)
    exact hstep L m z n rfl (hl n) (hjump n).2 (by linarith) (hb (n+1)).1
      (hb n).2.le rfl hpos hg hdiam ih (hcount L m z n rfl (hjump n).2 hz'
        (hb n).1 (hb n).2.le hpos hg (fun b a => hdiam b a n))

end QuantumPercolation
