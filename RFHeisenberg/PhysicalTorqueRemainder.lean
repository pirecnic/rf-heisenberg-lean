import RFHeisenberg.AngularCentering
import RFHeisenberg.AngularHessian
import RFHeisenberg.TorqueTaylor

/-! # Samplewise torque of the actual fourth-order angle change before cutoff -/

namespace RFHeisenberg
open Matrix Polynomial Real
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def quarticAngleAt (t : ℝ) (h : AngularJet d N) (q : Site d N → ℝ) (x : Site d N) :=
  quarticAngleValue t (h.first x) (h.second x) (h.third x) (q x)

theorem quartic_pinnedGradient (t : ℝ) (h : AngularJet d N) (q : Site d N → ℝ) (e : PinnedEdgeSlot d N) :
    pinnedGradient (quarticAngleAt t h q) e = quarticAngleValue t (pinnedGradient h.first e)
      (pinnedGradient h.second e) (pinnedGradient h.third e) (pinnedGradient q e) := by
  rcases e with ⟨x,i,b⟩
  cases b <;> cases he : nextSite x i <;> by_cases hl : (x i).val=0 <;>
    simp [pinnedGradient,quarticAngleAt,quarticAngleValue,he,hl] <;> ring

/-- Terms due solely to replacing real sines and cosines by their finite
polynomials. All quantities are evaluated in the same disorder sample. -/
def quarticTrigBudget (ξ : Field d N) (μ s t : ℝ) (h : AngularJet d N)
    (q : Site d N → ℝ) (x : Site d N) :=
  let v := quarticAngleAt t h q
  (∑ e, |pinnedIncidence d N e x| * (3*|pinnedGradient v e|^5)) +
    μ^2*(3*|v x|^5) + |t| * (|transverse ξ s x| * (3*|v x|^4)+|longitudinal ξ s x| * (3*|v x|^5))

theorem physical_fourth_trig_error (ξ : Field d N) (μ s t : ℝ) (h : AngularJet d N)
    (q : Site d N → ℝ) (x : Site d N) :
    |angularStationarity ξ μ t s (quarticAngleAt t h q) x-(fourthAngleTorqueJet ξ μ s h q x).eval t| ≤
      quarticTrigBudget ξ μ s t h q x := by
  let v := quarticAngleAt t h q
  let B := pinnedIncidence d N
  let a := transverse ξ s x
  let f := longitudinal ξ s x
  let E (e : PinnedEdgeSlot d N) := pinnedGradient v e
  let R (u : ℝ) := sin u-(u-u^3/6)
  let S (u : ℝ) := cos u-(1-u^2/2)
  have ht : transverse ξ (s+v x) x = a*cos (v x)-f*sin (v x) := by
    simp [transverse,longitudinal,a,f,Real.sin_add,Real.cos_add]; ring
  have he : (fourthAngleTorqueJet ξ μ s h q x).eval t =
      (∑ e, B e x * (E e-(E e)^3/6)) + μ^2*(v x-(v x)^3/6)-
      t*(a*(1-(v x)^2/2)-f*(v x-(v x)^3/6)) := by
    simp only [E,v,quartic_pinnedGradient]
    exact fourthAngleTorqueJet_eval .. 
  have hsum : (∑ e, B e x * sin (E e))-(∑ e, B e x*(E e-(E e)^3/6)) =
      ∑ e, B e x*R (E e) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _; dsimp [R]; ring
  have hdiff : angularStationarity ξ μ t s v x-(fourthAngleTorqueJet ξ μ s h q x).eval t =
      (∑ e, B e x * R (E e)) + μ^2*R (v x) - t*(a*S (v x)-f*R (v x)) := by
    unfold angularStationarity
    rw [ht,he,← hsum]
    dsimp only [B,E,R,S]
    ring
  change |angularStationarity ξ μ t s v x-_| ≤ _
  rw [hdiff]
  apply (abs_sub _ _).trans
  unfold quarticTrigBudget
  apply add_le_add
  · apply (abs_add_le ..).trans
    apply add_le_add
    · apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro e _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (sin_cubic_error _) (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg (sq_nonneg μ)]
      exact mul_le_mul_of_nonneg_left (sin_cubic_error _) (sq_nonneg μ)
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sub ..).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (cos_quadratic_error _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (sin_cubic_error _) (abs_nonneg _))

def polynomialAbsMass (P : ℝ[X]) := ∑ k ∈ P.support, |P.coeff k|

theorem polynomial_tail_five (P : ℝ[X]) (h : ∀ i<5, P.coeff i=0) (t : ℝ) (ht : |t|≤1) :
    |P.eval t| ≤ |t|^5 * polynomialAbsMass P := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum,polynomialAbsMass,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hi5 : 5 ≤ i := by
    by_contra! H
    exact (Polynomial.mem_support_iff.mp hi) (h i H)
  rw [abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg t) ht hi5) (abs_nonneg _)

/-- Difference polynomial after removing the expected fourth-order drift. -/
def torqueTailPolynomial (ξ : Field d N) (μ s : ℝ) (x : Site d N) :=
  fourthAngleTorqueJet ξ μ s (pinnedAngularJet ξ μ s) (centeredAngularFourth ξ μ s) x -
    monomial 4 (meanFourthTorque μ s x)

theorem torqueTailPolynomial_low (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ)
    (s : ℝ) (x : Site d N) : ∀ i<5, (torqueTailPolynomial ξ μ s x).coeff i = 0 := by
  obtain ⟨h1,h2,h3⟩ := fourthAngleTorqueJet_first_three ξ hp s x
  have h4 := fourthAngleTorqueJet_centered hd ξ μ s x
  intro i hi
  interval_cases i
  · simp [torqueTailPolynomial,coeff_zero_eq_eval_zero,fourthAngleTorqueJet_eval,quarticAngleValue,
      eval_monomial]
  all_goals simp [torqueTailPolynomial,coeff_monomial,h1,h2,h3,h4]

theorem physical_centered_torque_error (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ)
    (s t : ℝ) (ht : |t|≤1) (x : Site d N) :
    let h := pinnedAngularJet ξ μ s
    let q := centeredAngularFourth ξ μ s
    |angularStationarity ξ μ t s (quarticAngleAt t h q) x-t^4*meanFourthTorque μ s x| ≤
      quarticTrigBudget ξ μ s t h q x + |t|^5*polynomialAbsMass (torqueTailPolynomial ξ μ s x) := by
  let h := pinnedAngularJet ξ μ s
  let q := centeredAngularFourth ξ μ s
  let P := fourthAngleTorqueJet ξ μ s h q x
  have he : P.eval t-t^4*meanFourthTorque μ s x=(torqueTailPolynomial ξ μ s x).eval t := by
    simp [P,h,q,torqueTailPolynomial,eval_monomial,mul_comm]
  dsimp only
  apply (abs_sub_le _ (P.eval t) _).trans
  rw [he]
  exact add_le_add (physical_fourth_trig_error ..)
    (polynomial_tail_five _ (torqueTailPolynomial_low hd ξ hp s x) t ht)

end
end RFHeisenberg
