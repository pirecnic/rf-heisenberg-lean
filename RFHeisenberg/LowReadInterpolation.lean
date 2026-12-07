import RFHeisenberg.LocalizedResponseAngle
import RFHeisenberg.LowFactorMoments
import RFHeisenberg.SquareReadContraction

/-! The same finite angular interpolation for the first and second finite-read errors. -/
namespace RFHeisenberg
open Real MeasureTheory MvPolynomial
noncomputable section
variable {d N : ℕ}

theorem lowResponse_interpolation {j : ℕ} (hj : j=1 ∨ j=2) (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :
    physicalResponseOfOrder g μ s j x = ∑ i : Fin (j+1),
      physicalResponseOfOrder g μ (angularNode i) j x*angularCardinal j i s := by
  rcases hj with rfl|rfl
  · obtain ⟨P,hP,H⟩ := (low_angular_forms g μ x).1
    simpa only [H,physicalResponseOfOrder] using angular_interpolation P hP s
  · obtain ⟨P,hP,H⟩ := (low_angular_forms g μ x).2
    simpa only [H,physicalResponseOfOrder] using angular_interpolation P hP s

theorem lowResponse_field_cont (hd : 5≤d) {j : ℕ} (hj : j=1 ∨ j=2) (μ s : ℝ) (x : Site d N) :
    Continuous (fun g => physicalResponseOfOrder g μ s j x) := by
  rcases hj with rfl|rfl
  · exact (local_first_value_moments hd).1 μ s x
  · exact (local_second_value_moments hd).1 μ s x

theorem lowRead_interpolation (hd : 5≤d) {j : ℕ} (hj : j=1 ∨ j=2) (μ : ℝ) (x : Site d N)
    (r : ℕ) (g : Field d N) (s : ℝ) : higherReadError j μ s x r g =
      ∑ i : Fin (j+1), higherReadError j μ (angularNode i) x r g*angularCardinal j i s := by
  let ν := squareFieldLaw (Site d N) 1
  have hc : Continuous (readBallField x r g) := by
    apply continuous_pi
    intro y;by_cases hy : responseRadius x y≤r <;> simp [readBallField,hy,continuous_const,continuous_apply]
  have hI (i : Fin (j+1)) : Integrable (fun h => physicalResponseOfOrder (readBallField x r g h) μ (angularNode i) j x *
      angularCardinal j i s) ν := integrable_continuous_square (by norm_num)
    (((lowResponse_field_cont hd hj μ (angularNode i) x).comp hc).mul continuous_const)
  unfold higherReadError
  conv_lhs =>
    rw [lowResponse_interpolation hj g μ x s]
    enter [2,2,h]
    rw [lowResponse_interpolation hj (readBallField x r g h) μ x s]
  rw [integral_finset_sum _ (fun i _ => hI i)]
  simp only [integral_mul_const,sub_mul,Finset.sum_sub_distrib]
  rfl

theorem lowReadError_continuous (hd : 5≤d) {j : ℕ} (hj : j=1 ∨ j=2) (μ s : ℝ) (x : Site d N) (r : ℕ) :
    Continuous (higherReadError j μ s x r) :=
  (lowResponse_field_cont hd hj μ s x).sub
    (readBall_mean_continuous x r _ (lowResponse_field_cont hd hj μ s x))

theorem lowRead_derivative_bound {j : ℕ} (hj : j=1 ∨ j=2) (b : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {d N : ℕ}, 5≤d → ∀ (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ),
      exp (μ/256*r)*|iteratedDeriv b (fun a => higherReadError j μ a x r g) s| ≤ C*higherReadAmplitude j μ x r g := by
  obtain ⟨C,hC,H⟩ := angular_samples_deriv (n:=j) b
  refine ⟨C,hC,?_⟩
  intro d N hd μ x r g s
  have h := H (fun a => higherReadError j μ a x r g) (lowRead_interpolation hd hj μ x r g) s
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq
  simp only [higherReadAmplitude,abs_mul,abs_of_pos (exp_pos _),←Finset.mul_sum,mul_left_comm]

end
end RFHeisenberg
