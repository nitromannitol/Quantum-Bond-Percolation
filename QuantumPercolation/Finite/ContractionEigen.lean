import QuantumPercolation.Finite.OddDistanceTo
import QuantumPercolation.Finite.ParentInverse
import QuantumPercolation.WeightedDecay

/-! Apply the old weighted contraction to complementary eigenvectors
in the enlarged frozen space, including the empty exceptional set. -/

namespace QuantumPercolation.Finite

open Matrix Module.End
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The eigenvector equation on an invariant complementary restriction
is the homogeneous full-parent shifted matrix equation. -/
theorem shifted_mulVec_eq_zero_of_restrict_eigenvector
    (D : Matrix ι ι ℝ) (V : Submodule ℝ (EuclideanSpace ℝ ι))
    (hV : ∀ x ∈ Vᗮ, D.toEuclideanLin x ∈ Vᗮ)
    {t : ℝ} {v : Vᗮ}
    (hv : v ∈ eigenspace (D.toEuclideanLin.restrict hV) t) :
    (t • (1 : Matrix ι ι ℝ) - D) *ᵥ ⇑(v : EuclideanSpace ℝ ι) = 0 := by
  have h := congrArg Subtype.val (mem_eigenspace_iff.mp hv)
  have h' : D *ᵥ ⇑(v : EuclideanSpace ℝ ι) =
      t • ⇑(v : EuclideanSpace ℝ ι) := congrArg WithLp.ofLp h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h', sub_self]

/-- For an empty exceptional set, every eigenvector at an energy
with the old local-contraction hypothesis is in the discarded space. -/
theorem spectralSubspace_le_of_contraction_empty
    (D : Matrix ι ι ℝ) (U : Submodule ℝ (EuclideanSpace ℝ ι))
    (hU : ∀ v ∈ U, D.toEuclideanLin v ∈ U)
    (hperp : ∀ v ∈ Uᗮ, D.toEuclideanLin v ∈ Uᗮ)
    (dist : ι → ι → ℕ) (h : ℕ) (m : ℝ) (s : Set ℝ)
    (hlocal : ∀ t ∈ s, LocalContraction dist ∅ h D U t m) :
    spectralSubspace D.toEuclideanLin s ≤ U := by
  apply iSup_le
  intro t v hv
  let p := Uᗮ.starProjection v
  have hp : p ∈ Uᗮ := Uᗮ.starProjection_apply_mem v
  have hproj : v - p ∈ U := by
    simpa only [p, Submodule.orthogonal_orthogonal] using Uᗮ.sub_starProjection_mem_orthogonal v
  have hc : D.toEuclideanLin p = Uᗮ.starProjection (D.toEuclideanLin v) := by
    symm
    apply Submodule.eq_starProjection_of_mem_orthogonal (hperp p hp)
    rw [← map_sub, Submodule.orthogonal_orthogonal]
    exact hU _ hproj
  have hpe : D.toEuclideanLin p = t.val • p := by
    rw [hc, mem_eigenspace_iff.mp hv, map_smul]
  have hve : (⟨p, hp⟩ : Uᗮ) ∈ eigenspace (D.toEuclideanLin.restrict hperp) t.val :=
    mem_eigenspace_iff.mpr (Subtype.ext hpe)
  have he := shifted_mulVec_eq_zero_of_restrict_eigenvector D U hperp hve
  have hz := contraction_empty (hlocal t.val t.property) (v := ⇑p) (by simpa using hp) he
  have hpzero : p = 0 := PiLp.ext fun i => congrFun hz i
  simpa [hpzero] using hproj

variable {d : ℕ}

/-- Radial decay of all complementary eigenvectors whose energy has
the old-scale local contraction, including when their complement
is that of a larger frozen set. -/
theorem abs_oddEigenvector_le_of_contraction
    (Q : Finset (OddSite d)) (D : Matrix Q Q ℝ)
    (U V : Submodule ℝ (EuclideanSpace ℝ Q)) (hUV : U ≤ V)
    (hV : ∀ x ∈ Vᗮ, D.toEuclideanLin x ∈ Vᗮ)
    (G₀ : Finset Q) (G : Finset (OddSite d)) (hG : G.Nonempty)
    (hG₀ : ∀ i ∈ G₀, i.val ∈ G) (h : ℕ) (t m : ℝ)
    (hlocal : LocalContraction (fun i j : Q => oddDistance i.val j.val) G₀ h D U t m)
    (v : Vᗮ) (hv : v ∈ eigenspace (D.toEuclideanLin.restrict hV) t) (hn : ‖v‖ = 1) (j : Q) :
    |(v : EuclideanSpace ℝ Q) j| ≤ Real.exp (-m * (oddDistanceTo G hG j.val : ℝ)) := by
  let w : Q → ℝ := ⇑(v : EuclideanSpace ℝ Q)
  let φ : Q → ℝ := fun i => oddDistanceTo G hG i.val
  have horth : WithLp.toLp 2 w ∈ Uᗮ := by
    exact Submodule.orthogonal_le hUV v.property
  have he := shifted_mulVec_eq_zero_of_restrict_eigenvector D V hV hv
  have hl (i j : Q) : φ i - φ j ≤ oddDistance i.val j.val := by
    have hrad : (oddDistanceTo G hG i.val : ℝ) ≤
        (oddDistanceTo G hG j.val : ℝ) + oddDistance i.val j.val := by
      exact_mod_cast oddDistanceTo_le_add hG i.val j.val
    exact sub_le_iff_le_add.mpr (by simpa [φ, add_comm] using hrad)
  have hz (i : Q) (hi : i ∈ G₀) : φ i = 0 := by
    have hself : oddDistance i.val i.val = 0 := cellDist_self _
    have hr := oddDistanceTo_le hG i.val (hG₀ i hi)
    rw [hself] at hr
    change (oddDistanceTo G hG i.val : ℝ) = 0
    exact_mod_cast Nat.eq_zero_of_le_zero hr
  have hdec := contraction_decay hlocal horth he hl hz j
  have hmax : fieldMax G₀ w ≤ 1 := by
    apply fieldMax_le zero_le_one
    intro i _
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (v : EuclideanSpace ℝ Q) i).trans_eq hn
  exact hdec.trans (by
    simpa [w, φ] using mul_le_mul_of_nonneg_left hmax (Real.exp_pos (-m * φ j)).le)

end QuantumPercolation.Finite
