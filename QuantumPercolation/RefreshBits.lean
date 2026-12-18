import QuantumPercolation.Probability.BernoulliFields

/-! Resampling a prescribed subset of the activation bits leaves the shape field fixed. -/

namespace QuantumPercolation
open MeasureTheory

variable {ι α : Type} [MeasurableSpace α]

noncomputable def refreshBits (S : Set ι) (w : ι → Bool × α) (v : ι → Bool) :
    ι → Bool × α := by
  classical
  exact fun i => (if i ∈ S then v i else (w i).1, (w i).2)

theorem measurable_refreshBits (S : Set ι) :
    Measurable (fun z : (ι → Bool × α) × (ι → Bool) => refreshBits S z.1 z.2) := by
  classical
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ S <;> simp only [refreshBits,hi,if_true,if_false] <;> fun_prop

theorem refreshBits_law (S : Set ι) (μ : Measure Bool) (ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.infinitePi (fun _ : ι => μ.prod ν)).prod (Measure.infinitePi (fun _ : ι => μ))).map
      (fun z => refreshBits S z.1 z.2) = Measure.infinitePi (fun _ : ι => μ.prod ν) := by
  classical
  let f := fun i (z : (Bool × α) × Bool) =>
    (if i ∈ S then z.2 else z.1.1, z.1.2)
  have hf (i : ι) : Measurable (f i) := by
    by_cases hi : i ∈ S <;> simp only [f,hi,if_true,if_false] <;> fun_prop
  have he (i : ι) : ((μ.prod ν).prod μ).map (f i) = μ.prod ν := by
    by_cases hi : i ∈ S
    · have hswap := Measure.prod_swap (μ := μ.prod ν) (ν := μ)
      have h := Measure.map_prod_map μ (μ.prod ν) measurable_id measurable_snd
      rw [Measure.map_id,Measure.map_snd_prod,measure_univ,one_smul] at h
      rw [← hswap,Measure.map_map (by fun_prop) (by fun_prop)] at h
      simpa only [f, hi, if_true, Function.comp_def,Prod.map,id,Prod.swap] using h.symm
    · have h := Measure.map_fst_prod (μ := μ.prod ν) (ν := μ)
      rw [measure_univ,one_smul] at h
      simpa only [f,hi,if_false] using h
  have hzip := infinitePi_prod_map_zip (fun _ : ι => μ.prod ν) (fun _ => μ)
  have hmap := Measure.infinitePi_map_pi (fun _ : ι => (μ.prod ν).prod μ) hf
  simp only [he] at hmap
  rw [← hzip,Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  exact hmap

end QuantumPercolation
