import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The logarithmic two-dimensional center average for the collar projection. -/

namespace RFHeisenberg.Collar
noncomputable section
open MeasureTheory Set Metric Real
open scoped Interval

def centers : Set ℂ := ball (0:ℂ) (1/4)

private def cutoff (a r : ℝ) := (Iic (2:ℝ)).indicator (fun t => ((a+t)^2)⁻¹) r

private theorem radial_reduction {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, cutoff a ‖z‖) ≤ 2*volume.real (ball (0:ℂ) 1)*Real.log ((a+2)/a) := by
  rw [integral_fun_norm_addHaar volume (cutoff a)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul,nsmul_eq_mul]
  have he : (∫ r in Ioi (0:ℝ), r*cutoff a r) =
      ∫ r in Ioc (0:ℝ) 2, r*((a+r)^2)⁻¹ := by
    have h (r : ℝ) : r*cutoff a r = (Iic (2:ℝ)).indicator (fun t => t*((a+t)^2)⁻¹) r :=
      (Set.indicator_mul_right (Iic (2:ℝ)) (fun t => t) (fun t => ((a+t)^2)⁻¹)).symm
    simp_rw [h]
    rw [setIntegral_indicator measurableSet_Iic]
    rfl
  rw [he]
  norm_num only [Nat.cast_ofNat]
  rw [← mul_assoc]
  have hi : IntegrableOn (fun r : ℝ => (a+r)⁻¹) (Ioc 0 2) := by
    apply (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.add continuousOn_id |>.inv₀ (fun r hr => by
      have := (hr : 0 ≤ r ∧ r ≤ 2).1; positivity)
  have hj : IntegrableOn (fun r : ℝ => r*((a+r)^2)⁻¹) (Ioc 0 2) := by
    apply (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    apply continuousOn_id.mul
    apply ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    have := (hr : 0 ≤ r ∧ r ≤ 2).1; positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∫ r in Ioc (0:ℝ) 2, (a+r)⁻¹ := by
      apply setIntegral_mono_on hj hi measurableSet_Ioc
      intro r hr
      have hp : 0 < a+r := by linarith [hr.1]
      field_simp
      nlinarith [mul_pos ha hp]
    _ = Real.log ((a+2)/a) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
      rw [intervalIntegral.integral_comp_add_left (f:=fun r : ℝ => r⁻¹)]
      simpa [add_comm] using integral_inv_of_pos ha (show 0<a+2 by linarith)

/-- Integrating the shifted regularized kernel over the small disk costs a single logarithm. -/
theorem center_kernel_integral {a : ℝ} (ha : 0<a) (ha' : a ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∫ c in centers, ((a+‖z-c‖)^2)⁻¹) ≤
      2*volume.real (ball (0:ℂ) 1)*(Real.log 3+Real.log a⁻¹) := by
  let F (c : ℂ) := cutoff a ‖c‖
  have hi : Integrable F := by
    have hc : Continuous (fun c : ℂ => ((a+‖c‖)^2)⁻¹) := by
      apply Continuous.inv₀ ((continuous_const.add continuous_norm).pow 2)
      intro c; positivity
    have hI := hc.continuousOn.integrableOn_compact (μ:=volume) (K:=closedBall (0:ℂ) 2) (isCompact_closedBall ..)
    convert (integrable_indicator_iff measurableSet_closedBall).mpr hI using 1
    funext c
    simp only [F,cutoff,Set.indicator,Set.mem_Iic,mem_closedBall_zero_iff]
  have htr : Integrable (fun c : ℂ => F (z-c)) := hi.comp_sub_left z
  have hreal : (∫ c in centers, ((a+‖z-c‖)^2)⁻¹) = ∫ c in centers, F (z-c) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro c hc
    have hc' : ‖c‖ < 1/4 := mem_ball_zero_iff.mp hc
    have hlt : ‖z-c‖ ≤ 2 := by linarith [norm_sub_le z c]
    simp [F,cutoff,hlt]
  rw [hreal]
  calc
    _ ≤ ∫ c : ℂ, F (z-c) := setIntegral_le_integral htr <| Filter.Eventually.of_forall
      (fun c => Set.indicator_nonneg (fun _ _ => by positivity) _)
    _ = ∫ c : ℂ, F c := integral_sub_left_eq_self F volume z
    _ ≤ _ := by
      apply (radial_reduction ha).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.log_mul (by norm_num : (3:ℝ)≠0) (inv_ne_zero ha.ne'),← div_eq_mul_inv]
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ha.le)

end
end RFHeisenberg.Collar
