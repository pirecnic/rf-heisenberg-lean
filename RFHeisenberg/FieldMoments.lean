import RFHeisenberg.FieldLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! Scalar moments of a physical random-field coordinate. The negative fourth
cumulant is the distribution-specific input in the four-axis coefficient. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
namespace RFHeisenberg
noncomputable section

theorem integral_pow_fieldCoordinateLaw {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂fieldCoordinateLaw t) =
      (t - -t)⁻¹ * ((t ^ (k+1) - (-t) ^ (k+1)) / (k+1 : ℝ)) := by
  rw [fieldCoordinateLaw, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith : 0 ≤ t - -t),
    ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le (by linarith : -t ≤ t),
    integral_pow]

theorem integral_id_fieldCoordinateLaw {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, x ∂fieldCoordinateLaw t) = 0 := by
  simpa using integral_pow_fieldCoordinateLaw ht 1

theorem integral_sq_fieldCoordinateLaw {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 ∂fieldCoordinateLaw t) = t ^ 2 / 3 := by
  rw [integral_pow_fieldCoordinateLaw ht]
  push_cast
  field_simp [show t - -t ≠ 0 by linarith]
  ring

theorem integral_fourth_fieldCoordinateLaw {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, x ^ 4 ∂fieldCoordinateLaw t) = t ^ 4 / 5 := by
  rw [integral_pow_fieldCoordinateLaw ht]
  push_cast
  field_simp [show t - -t ≠ 0 by linarith]
  ring

theorem fourthCumulant_fieldCoordinateLaw {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, x ^ 4 ∂fieldCoordinateLaw t) -
      3 * (∫ x : ℝ, x ^ 2 ∂fieldCoordinateLaw t) ^ 2 = -(2/15) * t ^ 4 := by
  rw [integral_fourth_fieldCoordinateLaw ht, integral_sq_fieldCoordinateLaw ht]
  ring

theorem hasSubgaussianMGF_fieldCoordinateLaw {t : ℝ} (ht : 0 < t) :
    HasSubgaussianMGF (fun x : ℝ => x) ((‖t - -t‖₊ / 2) ^ 2) (fieldCoordinateLaw t) := by
  letI := isProbabilityMeasure_fieldCoordinateLaw ht
  exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero aemeasurable_id
    (ProbabilityTheory.ae_cond_mem measurableSet_Icc) (integral_id_fieldCoordinateLaw ht)

/-- A preassigned block of sites, and either one of the two physical coordinates. -/
theorem hasSubgaussianMGF_blockSum {ι : Type*} [Fintype ι] (s : Finset ι)
    {t : ℝ} (ht : 0 < t) (k : Fin 2) :
    HasSubgaussianMGF (fun g : ι → Fin 2 → ℝ => ∑ x ∈ s, g x k)
      (∑ _x ∈ s, ((‖t - -t‖₊ / 2)^2 : ℝ≥0)) (squareFieldLaw ι t) := by
  letI := isProbabilityMeasure_fieldSiteLaw ht
  have hI : iIndepFun (fun i (g : ι → Fin 2 → ℝ) => g i k) (squareFieldLaw ι t) :=
    iIndepFun_pi (μ := fun _ : ι => fieldSiteLaw t) (X := fun _ : ι => Function.eval k)
      (fun _ => (measurable_pi_apply k).aemeasurable)
  apply HasSubgaussianMGF.sum_of_iIndepFun hI
  intro i _
  have h := measurePreserving_fieldCoordinate ι ht i k
  have hσ := hasSubgaussianMGF_fieldCoordinateLaw ht
  rw [← h.map_eq] at hσ
  exact HasSubgaussianMGF.of_map h.aemeasurable hσ

end
end RFHeisenberg
