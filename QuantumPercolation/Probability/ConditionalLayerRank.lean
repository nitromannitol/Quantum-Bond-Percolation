import QuantumPercolation.FieldRank
import QuantumPercolation.Probability.ConditionalLayerTrial
import QuantumPercolation.Probability.ConditionalSchedule

/-! Identify the actual successful rounds with the evaluation vectors
used in the diagonal-dominance rank cap. -/

namespace QuantumPercolation.FiniteLaw
open scoped Matrix

theorem wordPrefix_self {γ : Type*} (n : ℕ) (w : Word γ n) :
    wordPrefix n n le_rfl w = w := by
  unfold wordPrefix
  have he : (fun i => wordEquivFin γ n w (Fin.castLE (le_refl n) i)) =
      wordEquivFin γ n w := by
    funext i
    rw [show Fin.castLE (le_refl n) i = i from Fin.ext rfl]
  rw [he, Equiv.symm_apply_apply]

theorem successTimes_mem_witness {α : Type*} (success : ∀ j, Word α j → α → Prop)
    (n : ℕ) (w : Word α n) {j : ℕ} (hj : j ∈ successTimes success n w) :
    ∃ h : j < n, success j (wordPrefix j n h.le w) (wordEquivFin α n w ⟨j, h⟩) := by
  classical
  induction n with
  | zero => simp [successTimes] at hj
  | succ n ih =>
    have hv : (j = n ∧ success n w.1 w.2) ∨ j ∈ successTimes success n w.1 := by
      rw [successTimes] at hj
      split at hj
      · exact (Finset.mem_insert.mp hj).imp_left (fun h => ⟨h, by assumption⟩)
      · exact Or.inr hj
    rcases hv with ⟨he, h⟩ | h
    · subst j
      refine ⟨Nat.lt_succ_self n, ?_⟩
      rw [wordPrefix_succ (le_refl n), wordPrefix_self]
      have hk : wordEquivFin α (n + 1) w ⟨n, Nat.lt_succ_self n⟩ = w.2 := by
        change @Fin.snoc n (fun _ => α) (wordEquivFin α n w.1) w.2 (Fin.last n) = _
        exact Fin.snoc_last _ _
      rwa [hk]
    · obtain ⟨hj₀, hsuccess⟩ := ih w.1 h
      refine ⟨Nat.lt_succ_of_lt hj₀, ?_⟩
      rw [wordPrefix_succ (Nat.le_of_lt hj₀)]
      have hk : wordEquivFin α (n + 1) w ⟨j, Nat.lt_succ_of_lt hj₀⟩ =
          wordEquivFin α n w.1 ⟨j, hj₀⟩ := by
        change @Fin.snoc n (fun _ => α) (wordEquivFin α n w.1) w.2
          (Fin.castSucc ⟨j, hj₀⟩) = _
        exact Fin.snoc_castSucc _ _ _
      rwa [hk]

namespace MarkLayers

variable {ι G : Type} [DecidableEq ι] [Fintype G] (rule : MarkLayers ι (G → ℝ))

/-- Recover an input and a selected qualifying site from each successful
round of the actual run. The same fully sampled map evaluates all inputs. -/
noncomputable def successfulLayerData (T : Matrix ι G ℝ) (threshold : ℝ)
    (n : ℕ) (w : Word (ι → Bool) n)
    (j : successTimes (rule.layerSuccess T.mulVecLin threshold) n w) :
    (G → ℝ) × ι :=
  let h := (successTimes_mem_witness (rule.layerSuccess T.mulVecLin threshold) n w j.property).choose_spec
  (h.choose, h.choose_spec.choose_spec.2.choose)

theorem successfulLayerData_diag (T : Matrix ι G ℝ) (threshold : ℝ)
    (n : ℕ) (w : Word (ι → Bool) n)
    (j : successTimes (rule.layerSuccess T.mulVecLin threshold) n w) :
    threshold ≤ |(T *ᵥ (rule.successfulLayerData T threshold n w j).1)
      (rule.successfulLayerData T threshold n w j).2| := by
  unfold successfulLayerData
  let h := (successTimes_mem_witness (rule.layerSuccess T.mulVecLin threshold) n w j.property).choose_spec
  exact h.choose_spec.choose_spec.2.choose_spec.2.2

/-- The rank bound applied to the rows indexed by actual successful
layers. Off-diagonal inputs are the earlier/later field estimates of
Section 5.2. The diagonal lower bound follows from success itself. -/
theorem successTimes_card_le_of_field_bounds (T : Matrix ι G ℝ)
    (n : ℕ) (w : Word (ι → Bool) n) {A : ℝ} {k : ℕ} (hk : Fintype.card G ≤ k)
    (hδ : rule.δ ≤ 1) (hgap : k * (Real.sqrt rule.δ + 2 * rule.δ * A) < 1 / (4 * A))
    (hearly : ∀ (i j : successTimes (rule.layerSuccess T.mulVecLin (1 / (4 * A))) n w), j < i →
      |(T *ᵥ (rule.successfulLayerData T (1 / (4 * A)) n w i).1)
        (rule.successfulLayerData T (1 / (4 * A)) n w j).2| ≤ Real.sqrt rule.δ + 2 * rule.δ * A)
    (hlate : ∀ (i j : successTimes (rule.layerSuccess T.mulVecLin (1 / (4 * A))) n w), i < j →
      |(T *ᵥ (rule.successfulLayerData T (1 / (4 * A)) n w i).1)
        (rule.successfulLayerData T (1 / (4 * A)) n w j).2| ≤ rule.δ * (1 + 2 * A)) :
    (successTimes (rule.layerSuccess T.mulVecLin (1 / (4 * A))) n w).card ≤ k :=
  success_layer_cap T _
    (fun j => (rule.successfulLayerData T (1 / (4 * A)) n w j).2)
    (fun j => (rule.successfulLayerData T (1 / (4 * A)) n w j).1) hk hδ rule.δ_pos.le hgap
    (fun j => rule.successfulLayerData_diag T (1 / (4 * A)) n w j) hearly hlate

end MarkLayers
end QuantumPercolation.FiniteLaw
