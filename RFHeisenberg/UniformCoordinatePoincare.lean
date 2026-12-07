import RFHeisenberg.FieldMoments
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.Polynomial

/-! # Coordinate Poincaré inequality for square-field perturbation coefficients

Every coefficient used in (NF.2) has scalar degree at most four. On this
space the difference between the derivative energy and the centered second
moment is written explicitly as a nonnegative quadratic form.
-/

namespace RFHeisenberg
open MeasureTheory ProbabilityTheory Set Polynomial
open scoped Polynomial
noncomputable section

theorem integrable_continuous_unit_coordinate {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (fieldCoordinateLaw 1) := by
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := (1:ℝ)) |>.image hf.norm).bddAbove
  apply Integrable.of_bound hf.aestronglyMeasurable b
  filter_upwards [ae_cond_mem (μ := (volume : Measure ℝ)) (s := Icc (-1:ℝ) 1) measurableSet_Icc] with x hx
  exact hb (mem_image_of_mem _ hx)

theorem degree_eight_integral (P : ℝ[X]) (hP : P.natDegree < 9) :
    (∫ x : ℝ, P.eval x ∂fieldCoordinateLaw 1) =
      P.coeff 0 + P.coeff 2/3 + P.coeff 4/5 + P.coeff 6/7 + P.coeff 8/9 := by
  have h (x : ℝ) : P.eval x = ∑ i ∈ Finset.range 9, P.coeff i * x^i := by
    simpa using Polynomial.aeval_eq_sum_range' hP x
  have hint (i : ℕ) : Integrable (fun x : ℝ => P.coeff i * x^i) (fieldCoordinateLaw 1) := by
    exact integrable_continuous_unit_coordinate (continuous_const.mul (continuous_id.pow i))
  simp_rw [h]
  rw [integral_finset_sum _ (fun i _ => hint i)]
  simp_rw [integral_const_mul,integral_pow_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)]
  norm_num [Finset.sum_range_succ]
  ring

def quarticCoordinate (A : Fin 5 → ℝ) : ℝ[X] :=
  C (A 0)+C (A 1)*X+C (A 2)*X^2+C (A 3)*X^3+C (A 4)*X^4

private theorem quartic_degree (A : Fin 5 → ℝ) : (quarticCoordinate A).natDegree ≤ 4 := by
  unfold quarticCoordinate
  compute_degree

private theorem quartic_derivative (A : Fin 5 → ℝ) :
    derivative (quarticCoordinate A) =
      C (A 1) + C (2*A 2)*X + C (3*A 3)*X^2 + C (4*A 4)*X^3 := by
  simp [quarticCoordinate,derivative_pow]
  ring

theorem scalar_quartic_poincare (A : Fin 5 → ℝ) :
    (∫ x : ℝ, ((quarticCoordinate A).eval x)^2 ∂fieldCoordinateLaw 1) -
       (∫ x : ℝ, (quarticCoordinate A).eval x ∂fieldCoordinateLaw 1)^2 ≤
      ∫ x : ℝ, ((derivative (quarticCoordinate A)).eval x)^2 ∂fieldCoordinateLaw 1 := by
  let P := quarticCoordinate A
  let Q := derivative P
  have hP : P.natDegree ≤ 4 := quartic_degree A
  have hQ : Q.natDegree ≤ 3 := by
    change (derivative P).natDegree ≤ 3
    have h := Polynomial.natDegree_derivative_le P
    omega
  have hs (p : ℝ[X]) (hp : p.natDegree ≤ 4) : (p^2).natDegree < 9 := by
    have h := Polynomial.natDegree_pow_le (n := 2) (p := p)
    omega
  have h₁ := degree_eight_integral (P^2) (hs P hP)
  have h₂ := degree_eight_integral P (by omega)
  have h₃ := degree_eight_integral (Q^2) (hs Q (by omega))
  simp only [eval_pow] at h₁ h₃
  change (∫ x : ℝ, (P.eval x)^2 ∂fieldCoordinateLaw 1) - _ ≤
    ∫ x : ℝ, (Q.eval x)^2 ∂fieldCoordinateLaw 1
  rw [h₁,h₂,h₃]
  dsimp only [Q,P]
  rw [quartic_derivative]
  have hc (W : ℝ[X]) (n : ℕ) : (W^2).coeff n =
      ∑ i ∈ Finset.range (n+1), W.coeff i * W.coeff (n-i) := by
    rw [pow_two,coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => W.coeff i * W.coeff j) n
  simp only [hc,Finset.sum_range_succ,Finset.sum_range_zero,quarticCoordinate,
    coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C]
  norm_num
  nlinarith only [sq_nonneg (A 1+(6/5:ℝ)*A 3),sq_nonneg (A 3),
    sq_nonneg (A 2+(60/49:ℝ)*A 4),sq_nonneg (A 4)]

theorem unit_coordinate_poincare (P : ℝ[X]) (hP : P.natDegree ≤ 4) :
    (∫ x : ℝ, (P.eval x)^2 ∂fieldCoordinateLaw 1) -
       (∫ x : ℝ, P.eval x ∂fieldCoordinateLaw 1)^2 ≤
      ∫ x : ℝ, (P.derivative.eval x)^2 ∂fieldCoordinateLaw 1 := by
  let A (i : Fin 5) := P.coeff i
  have hp : quarticCoordinate A = P := by
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (n := 5) (by omega)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,mul_one,zero_add]
    rfl
  simpa only [hp] using scalar_quartic_poincare A

end
end RFHeisenberg
