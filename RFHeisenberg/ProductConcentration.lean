import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Tensorizing concentration one coordinate at a time. For each fixed prefix
the last coordinate is integrated against its original probability law. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
namespace RFHeisenberg

/-- The step for removing the last independent coordinate. The range endpoints
may depend on the prefix: only their common length is used in the bound. -/
theorem hasSubgaussianMGF_prod_step
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α × β → ℝ) (hf : Measurable f) (A B : ℝ)
    (hbound : ∀ z, f z ∈ Icc A B) (K c : ℝ≥0)
    (hwidth : ∀ x, ∃ a b : ℝ, (‖b - a‖₊ / 2) ^ 2 = K ∧ ∀ y, f (x,y) ∈ Icc a b)
    (hprefix : HasSubgaussianMGF
        (fun x => (∫ y, f (x,y) ∂ν) - ∫ z, f z ∂μ.prod ν) c μ) :
    HasSubgaussianMGF (fun z => f z - ∫ v, f v ∂μ.prod ν) (c + K) (μ.prod ν) := by
  let m := ∫ v, f v ∂μ.prod ν
  let h := fun x => ∫ y, f (x,y) ∂ν
  have hslice (x : α) :
      HasSubgaussianMGF (fun y => f (x,y) - h x) K ν := by
    obtain ⟨a,b,hk,hb⟩ := hwidth x
    have hm : Measurable (fun y => f (x,y)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    simpa only [h, hk] using
      (hasSubgaussianMGF_of_mem_Icc hm.aemeasurable (Filter.Eventually.of_forall hb))
  have hi (v : ℝ) : Integrable (fun z => exp (v * (f z - m))) (μ.prod ν) := by
    apply integrable_exp_mul_of_mem_Icc (hf.sub_const m).aemeasurable
      (a := A-m) (b := B-m)
    exact Filter.Eventually.of_forall fun z =>
      ⟨sub_le_sub_right (hbound z).1 m, sub_le_sub_right (hbound z).2 m⟩
  refine ⟨hi, fun v => ?_⟩
  change (∫ z, exp (v * (f z - m)) ∂μ.prod ν) ≤ _
  rw [integral_prod _ (hi v)]
  have hfactor (x : α) :
      (∫ y, exp (v * (f (x,y) - m)) ∂ν) =
      exp (v * (h x - m)) * mgf (fun y => f (x,y) - h x) ν v := by
    unfold mgf
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by
      change exp (v * (f (x,y) - m)) =
        exp (v * (h x - m)) * exp (v * (f (x,y) - h x))
      rw [← Real.exp_add]
      congr 1
      ring)
  simp_rw [hfactor]
  calc
    _ ≤ ∫ x, exp (v * (h x - m)) * exp ((K : ℝ) * v^2 / 2) ∂μ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x => mul_nonneg (exp_nonneg _)
          (integral_nonneg fun _ => exp_nonneg _)
      · exact (hprefix.integrable_exp_mul v).mul_const _
      · exact Filter.Eventually.of_forall fun x =>
          mul_le_mul_of_nonneg_left ((hslice x).mgf_le v) (exp_nonneg _)
    _ = mgf (fun x => h x-m) μ v * exp ((K : ℝ) * v^2/2) := integral_mul_const _ _
    _ ≤ exp ((c : ℝ)*v^2/2) * exp ((K : ℝ)*v^2/2) :=
      mul_le_mul_of_nonneg_right (hprefix.mgf_le v) (exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

end RFHeisenberg
