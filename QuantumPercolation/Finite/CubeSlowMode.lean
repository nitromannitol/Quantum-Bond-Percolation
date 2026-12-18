import QuantumPercolation.Finite.CubeSeries
import QuantumPercolation.BoxRate

/-! Normalized distant finite modes give eigenvectors with no positive
exponential decay rate. -/
namespace QuantumPercolation.Finite
open LatticeProb
open scoped InnerProductSpace ENNReal
noncomputable section
variable {d : ℕ}

theorem card_largeCubeFinset (c : Site d) (r : ℕ) :
    (largeCubeFinset c r).card = (2*r+1)^d := by
  rw [largeCubeFinset, Fintype.card_piFinset]
  have he (i : Fin d) : (Finset.Icc (c i-(r:ℤ)) (c i+(r:ℤ))).card = 2*r+1 := by
    rw [Int.card_Icc]
    omega
  simp_rw [he]
  simp

/-- A unit wave supported on at most N sites has a coordinate of modulus
at least 1/(N+1). -/
theorem exists_large_coordinate {u : Waves (Site d)} (hu : ‖u‖ = 1)
    (S : Finset (Site d)) {N : ℕ} (hN : S.card ≤ N)
    (hsupp : ∀ x ∉ S, u x = 0) :
    ∃ x ∈ S, 1/((N:ℝ)+1) ≤ ‖u x‖ := by
  classical
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  have hsum : (∑ x ∈ S, ‖u x‖^2) = 1 := by
    have ht : (∑' x : Site d, ‖u x‖^2) = 1 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hu, one_pow] using h.symm
    rwa [tsum_eq_sum (s := S) (fun x hx => by rw [hsupp x hx]; simp)] at ht
  by_contra! hn
  have hε : 0 < 1/((N:ℝ)+1) := by positivity
  have hle : (∑ x ∈ S, ‖u x‖^2) ≤ (N:ℝ) * (1/((N:ℝ)+1))^2 := by
    calc
      _ ≤ ∑ x ∈ S, (1/((N:ℝ)+1))^2 :=
        Finset.sum_le_sum (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hn x hx).le _)
      _ = (S.card:ℝ) * (1/((N:ℝ)+1))^2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (sq_nonneg _)
  have hlt : (N:ℝ) * (1/((N:ℝ)+1))^2 < 1 := by
    calc
      _ = (N:ℝ) / ((N:ℝ)+1)^2 := by rw [div_pow, one_pow, mul_one_div]
      _ < 1 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (N:ℝ)])
  rw [hsum] at hle
  exact (hle.trans_lt hlt).false

/-- A harmonic superposition of disjoint normalized modes at distances at
least j² fails every positive exponential decay rate about the origin. -/
theorem harmonic_modes_not_decay (u : ℕ → Waves (Site d)) (hu : Orthonormal ℂ u)
    (S : ℕ → Finset (Site d)) (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hsupp : ∀ j x, x ∉ S j → u j x = 0) (N : ℕ) (hN : ∀ j, (S j).card ≤ N)
    (hfar : ∀ j x, x ∈ S j → j^2 ≤ latticeDist x 0) {γ : ℝ} (hγ : 0 < γ) :
    ¬ LatticeDecay (fun x : Site d => x) γ (∑' j, harmonicCoeff j • u j) := by
  rintro ⟨C,hC,hdec⟩
  let ε : ℝ := 1/((N:ℝ)+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
    (absorb_surface (2*C/ε) 1 (m := 4*γ) (by positivity))
  let j := max J 1
  have hj : (1:ℝ) ≤ j := by exact_mod_cast (le_max_right J 1)
  have hj' : 0 < (j:ℝ) := zero_lt_one.trans_le hj
  obtain ⟨x,hx,hpeak⟩ := exists_large_coordinate (hu.1 j) (S j) (hN j) (hsupp j)
  have hval := hdec x
  rw [harmonic_modes_apply_of_mem u hu S hdis hsupp j hx, norm_mul, norm_harmonicCoeff] at hval
  have hd : (j:ℝ)^2 ≤ latticeDist x 0 := by exact_mod_cast hfar j x hx
  have hd' : (j:ℝ) ≤ latticeDist x 0 := (by nlinarith : (j:ℝ) ≤ (j:ℝ)^2).trans hd
  have hlow : ε / ((j:ℝ)+1) ≤ C * Real.exp (-γ*(j:ℝ)) := by
    calc
      _ = (1/((j:ℝ)+1)) * ε := by ring
      _ ≤ (1/((j:ℝ)+1)) * ‖u j x‖ := mul_le_mul_of_nonneg_left hpeak (by positivity)
      _ ≤ C * Real.exp (-γ*latticeDist x 0) := hval
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hd' (neg_nonpos.mpr hγ.le))) hC.le
  have hlarge : 1 ≤ (2*C/ε) * (j:ℝ) * Real.exp (-γ*(j:ℝ)) := by
    have hmul := (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mp hlow
    have hbound : ε ≤ 2*C*(j:ℝ)*Real.exp (-γ*(j:ℝ)) := by
      calc
        _ ≤ C * Real.exp (-γ*(j:ℝ)) * ((j:ℝ)+1) := hmul
        _ ≤ C * Real.exp (-γ*(j:ℝ)) * (2*(j:ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    apply (le_of_mul_le_mul_right ?_ hε)
    calc
      _ = ε := one_mul _
      _ ≤ 2*C*(j:ℝ)*Real.exp (-γ*(j:ℝ)) := hbound
      _ = _ := by field_simp
  have hab := hJ j (le_max_left _ _)
  have hab' : (2*C/ε) * (j:ℝ) * Real.exp (-γ*(j:ℝ)) ≤ Real.exp (-(γ/2)*(j:ℝ)) := by
    simpa only [pow_one, show -(4*γ)*(j:ℝ)/4 = -γ*(j:ℝ) by ring,
      show -(4*γ/8) = -(γ/2) by ring] using hab
  exact ((hlarge.trans hab').trans_lt (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos hγ)) hj'))).false

end
end QuantumPercolation.Finite
