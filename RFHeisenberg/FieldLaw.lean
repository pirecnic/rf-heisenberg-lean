import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! The continuous-spin model uses independent sites and independent coordinates,
with each coordinate sampled from normalized Lebesgue measure on the physical
interval `[-t,t]`. Here we construct that law for any finite site set. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RFHeisenberg
noncomputable section

/-- Physical law of either Cartesian coordinate, for field strength `t > 0`. -/
def fieldCoordinateLaw (t : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc (-t) t)

/-- The product law on the two Cartesian coordinates at a single site. -/
def fieldSiteLaw (t : ℝ) : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 => fieldCoordinateLaw t)

/-- The product over all sites of the two-dimensional square-uniform law. -/
def squareFieldLaw (ι : Type*) [Fintype ι] (t : ℝ) : Measure (ι → Fin 2 → ℝ) :=
  Measure.pi (fun _ : ι => fieldSiteLaw t)

theorem isProbabilityMeasure_fieldCoordinateLaw {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (fieldCoordinateLaw t) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_fieldSiteLaw {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (fieldSiteLaw t) := by
  letI := isProbabilityMeasure_fieldCoordinateLaw ht
  unfold fieldSiteLaw
  infer_instance

theorem isProbabilityMeasure_squareFieldLaw (ι : Type*) [Fintype ι] {t : ℝ}
    (ht : 0 < t) : IsProbabilityMeasure (squareFieldLaw ι t) := by
  letI := isProbabilityMeasure_fieldSiteLaw ht
  unfold squareFieldLaw
  infer_instance

theorem measurePreserving_fieldSite (ι : Type*) [Fintype ι] {t : ℝ} (ht : 0 < t)
    (x : ι) : MeasurePreserving (fun g : ι → Fin 2 → ℝ => g x)
      (squareFieldLaw ι t) (fieldSiteLaw t) := by
  letI := isProbabilityMeasure_fieldSiteLaw ht
  exact measurePreserving_eval (fun _ : ι => fieldSiteLaw t) x

theorem measurePreserving_fieldCoordinate (ι : Type*) [Fintype ι] {t : ℝ} (ht : 0 < t)
    (x : ι) (i : Fin 2) : MeasurePreserving (fun g : ι → Fin 2 → ℝ => g x i)
      (squareFieldLaw ι t) (fieldCoordinateLaw t) := by
  letI := isProbabilityMeasure_fieldCoordinateLaw ht
  exact (measurePreserving_eval (fun _ : Fin 2 => fieldCoordinateLaw t) i).comp
    (measurePreserving_fieldSite ι ht x)

theorem iIndepFun_fieldSites (ι : Type*) [Fintype ι] {t : ℝ} (ht : 0 < t) :
    iIndepFun (fun x (g : ι → Fin 2 → ℝ) => g x) (squareFieldLaw ι t) := by
  letI := isProbabilityMeasure_fieldSiteLaw ht
  exact iIndepFun_pi (μ := fun _ : ι => fieldSiteLaw t)
    (X := fun _ : ι => id) (fun _ => aemeasurable_id)

theorem iIndepFun_siteCoordinates {t : ℝ} (ht : 0 < t) :
    iIndepFun (fun i (g : Fin 2 → ℝ) => g i) (fieldSiteLaw t) := by
  letI := isProbabilityMeasure_fieldCoordinateLaw ht
  exact iIndepFun_pi (μ := fun _ : Fin 2 => fieldCoordinateLaw t)
    (X := fun _ : Fin 2 => id) (fun _ => aemeasurable_id)

/-- Every coordinate of the actual field lies in the prescribed range a.s. -/
theorem ae_field_in_square (ι : Type*) [Fintype ι] {t : ℝ} (ht : 0 < t) :
    ∀ᵐ g ∂squareFieldLaw ι t, ∀ x i, g x i ∈ Icc (-t) t := by
  refine ae_all_iff.2 fun x => ae_all_iff.2 fun i => ?_
  exact (measurePreserving_fieldCoordinate ι ht x i).quasiMeasurePreserving.ae
    (ProbabilityTheory.ae_cond_mem measurableSet_Icc)

end
end RFHeisenberg
