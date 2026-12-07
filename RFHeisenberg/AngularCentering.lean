import RFHeisenberg.MeanFourthTorque
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Polynomial.Div

/-! # Centered fourth angular response in the physical box (NF.1)

The inverse acts on the sample fourth torque minus its square-law mean.
Inserting this response into the edge, mass and field polynomials leaves
the deterministic fourth harmonic at each physical site.
-/

namespace RFHeisenberg
open MeasureTheory Matrix Polynomial
open scoped Matrix Polynomial
noncomputable section
variable {d N : ℕ}

/-- The actual fourth residual from the three solved coefficient equations. -/
def rawFourthTorque (ξ : Field d N) (μ s : ℝ) (x : Site d N) : ℝ :=
  (torqueJet ξ μ s (pinnedAngularJet ξ μ s) x).coeff 4

def meanFourthTorque (μ s : ℝ) (x : Site d N) : ℝ :=
  ∫ ξ : Field d N, rawFourthTorque ξ μ s x ∂squareFieldLaw (Site d N) 1

/-- The finite-box coefficient `H₄ = -G(C₄ - 𝔼 C₄)` in (NF.1). -/
def centeredAngularFourth (ξ : Field d N) (μ s : ℝ) : Site d N → ℝ :=
  -((angularOperator d N μ)⁻¹ *ᵥ (rawFourthTorque ξ μ s - meanFourthTorque μ s))

theorem rawFourthTorque_integrable (μ s : ℝ) (x : Site d N) :
    Integrable (fun ξ => rawFourthTorque ξ μ s x) (squareFieldLaw (Site d N) 1) := by
  obtain ⟨P,_,he⟩ := exists_homogeneous_fourth_torque μ s x
  apply integrable_continuous_square (by norm_num)
  have hh : (fun ξ => rawFourthTorque ξ μ s x) = evalField P := funext (fun ξ => (he ξ).symm)
  rw [hh]
  exact P.continuous_eval.comp (continuous_pi (fun i =>
    (continuous_apply i.2).comp (continuous_apply i.1)))

private theorem centeredRaw_integrable (μ s : ℝ) (x : Site d N) :
    Integrable (fun ξ => rawFourthTorque ξ μ s x - meanFourthTorque μ s x)
      (squareFieldLaw (Site d N) 1) := by
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) (by norm_num : 0 < (1:ℝ))
  exact (rawFourthTorque_integrable μ s x).sub (integrable_const _)

theorem centeredAngularFourth_integrable (μ s : ℝ) (x : Site d N) :
    Integrable (fun ξ => centeredAngularFourth ξ μ s x) (squareFieldLaw (Site d N) 1) := by
  exact (integrable_finset_sum Finset.univ (fun y _ =>
    (centeredRaw_integrable μ s y).const_mul ((angularOperator d N μ)⁻¹ x y))).neg

theorem centeredAngularFourth_mean_zero (μ s : ℝ) (x : Site d N) :
    (∫ ξ : Field d N, centeredAngularFourth ξ μ s x ∂squareFieldLaw (Site d N) 1) = 0 := by
  letI := isProbabilityMeasure_squareFieldLaw (Site d N) (by norm_num : 0 < (1:ℝ))
  change (∫ ξ : Field d N, -(∑ y, (angularOperator d N μ)⁻¹ x y *
    (rawFourthTorque ξ μ s y - meanFourthTorque μ s y)) ∂_) = 0
  rw [integral_neg, integral_finset_sum _ (fun y _ =>
    (centeredRaw_integrable μ s y).const_mul _)]
  simp [integral_const_mul,integral_sub (rawFourthTorque_integrable μ s _) (integrable_const _),
    meanFourthTorque]

theorem centeredAngularFourth_equation (hd : 0 < d) (ξ : Field d N) (μ s : ℝ) :
    angularOperator d N μ *ᵥ centeredAngularFourth ξ μ s =
      -(rawFourthTorque ξ μ s - meanFourthTorque μ s) := by
  have hA : (angularOperator d N μ).PosDef := by
    rw [angularOperator_eq]
    exact (pinnedLaplacian_posDef hd).add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg μ))
  rw [centeredAngularFourth, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mulVec]

private def sinePolynomial (p : ℝ[X]) := p - C (1/6:ℝ)*p^3

private def fieldPolynomial (f a : ℝ) (p : ℝ[X]) :=
  monomial 1 1 * (C a - C f*p - C (a/2)*p^2 + C (f/6)*p^3)

/-- Torque polynomial with the fourth angle inserted before taking the
edge sine, mass sine and projected field expansions. -/
def fourthAngleTorqueJet (ξ : Field d N) (μ s : ℝ) (h : AngularJet d N)
    (q : Site d N → ℝ) (x : Site d N) : ℝ[X] :=
  let p := jetPolynomial (h.first x) (h.second x) (h.third x) + monomial 4 (q x)
  (∑ e, C (pinnedIncidence d N e x) * sinePolynomial
    (jetPolynomial (pinnedGradient h.first e) (pinnedGradient h.second e) (pinnedGradient h.third e) +
      monomial 4 (pinnedGradient q e))) +
    C (μ^2) * sinePolynomial p - fieldPolynomial (longitudinal ξ s x) (transverse ξ s x) p

def quarticAngleValue (t u v w q : ℝ) := t*u+t^2*v+t^3*w+t^4*q

theorem fourthAngleTorqueJet_eval (ξ : Field d N) (μ s : ℝ) (h : AngularJet d N)
    (q : Site d N → ℝ) (x : Site d N) (t : ℝ) :
    let p := quarticAngleValue t (h.first x) (h.second x) (h.third x) (q x)
    let e := fun j => quarticAngleValue t (pinnedGradient h.first j) (pinnedGradient h.second j)
      (pinnedGradient h.third j) (pinnedGradient q j)
    (fourthAngleTorqueJet ξ μ s h q x).eval t =
      (∑ j, pinnedIncidence d N j x * (e j-(e j)^3/6)) +
      μ^2*(p-p^3/6)-t*(transverse ξ s x*(1-p^2/2)-longitudinal ξ s x*(p-p^3/6)) := by
  have hval (u v w q : ℝ) :
      (jetPolynomial u v w+monomial 4 q).eval t = quarticAngleValue t u v w q := by
    simp [jetPolynomial,quarticAngleValue,Polynomial.eval_monomial]; ring
  dsimp only
  simp only [fourthAngleTorqueJet,sinePolynomial,fieldPolynomial,eval_finset_sum,eval_sub,
    eval_add,eval_mul,eval_C,eval_pow,hval,eval_monomial,one_mul,pow_one,one_div,div_eq_inv_mul]
  congr 1 <;> first | ring | (apply Finset.sum_congr rfl; intros; ring)

private theorem sine_insert (u v w q : ℝ) {k : ℕ} (hk : k ≤ 4) :
    (sinePolynomial (jetPolynomial u v w + monomial 4 q)).coeff k =
      (sineJet u v w).coeff k + (monomial 4 q).coeff k := by
  let p := jetPolynomial u v w
  obtain ⟨r,hr⟩ : X ∣ p := Polynomial.X_dvd_iff.mpr (by simp [p,jetPolynomial,coeff_monomial])
  have h : X^5 ∣ sinePolynomial (p + monomial 4 q) - sinePolynomial p - monomial 4 q := by
    refine ⟨-C (1/6:ℝ) * (3*X*r^2*C q + 3*X^4*r*(C q)^2 + X^7*(C q)^3),?_⟩
    rw [hr,← C_mul_X_pow_eq_monomial]
    unfold sinePolynomial
    ring
  have he := Polynomial.X_pow_dvd_iff.mp h k (by omega)
  simp only [coeff_sub] at he
  change (sinePolynomial (p + monomial 4 q)).coeff k = (sinePolynomial p).coeff k + _
  linarith only [he]

private theorem field_insert (f a u v w q : ℝ) {k : ℕ} (hk : k ≤ 4) :
    (fieldPolynomial f a (jetPolynomial u v w + monomial 4 q)).coeff k =
      (sourceJet f a u v w).coeff k := by
  let p := jetPolynomial u v w
  let Q : ℝ[X] := C q * X^4
  have h : X^5 ∣ fieldPolynomial f a (p + monomial 4 q) - fieldPolynomial f a p := by
    refine ⟨C q*(-C f - C (a/2)*(2*p+Q) + C (f/6)*(3*p^2+3*p*Q+Q^2)),?_⟩
    simp only [fieldPolynomial,← C_mul_X_pow_eq_monomial, C_1, one_mul,pow_one,Q]
    ring
  have he := Polynomial.X_pow_dvd_iff.mp h k (by omega)
  rw [coeff_sub] at he
  exact sub_eq_zero.mp he

private theorem angularOperator_at (μ : ℝ) (q : Site d N → ℝ) (x : Site d N) :
    (angularOperator d N μ *ᵥ q) x = (∑ e, pinnedIncidence d N e x * pinnedGradient q e) +
      μ^2 * q x := by
  rw [angularOperator_eq,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,pinnedLaplacian,
    ← Matrix.mulVec_mulVec,pinnedIncidence_mulVec]
  rfl

/-- In every degree through four the only change is the degree-four
monomial obtained by applying the actual pinned angular matrix to `q`. -/
theorem fourthAngleTorqueJet_coeff (ξ : Field d N) (μ s : ℝ) (h : AngularJet d N)
    (q : Site d N → ℝ) (x : Site d N) {k : ℕ} (hk : k ≤ 4) :
    (fourthAngleTorqueJet ξ μ s h q x).coeff k = (torqueJet ξ μ s h x).coeff k +
      (if 4 = k then (angularOperator d N μ *ᵥ q) x else 0) := by
  simp only [fourthAngleTorqueJet,torqueJet,coeff_sub,coeff_add,finset_sum_coeff,coeff_C_mul,
    sine_insert _ _ _ _ hk,field_insert _ _ _ _ _ _ hk,coeff_monomial]
  by_cases he : 4 = k
  · simp only [he,if_true,angularOperator_at,mul_add,Finset.sum_add_distrib]
    ring
  · simp [he]

/-- The centered fourth equation leaves exactly the measured fourth
torque in the coefficient of the fully substituted finite polynomial. -/
theorem fourthAngleTorqueJet_centered (hd : 0 < d) (ξ : Field d N) (μ s : ℝ) (x : Site d N) :
    (fourthAngleTorqueJet ξ μ s (pinnedAngularJet ξ μ s) (centeredAngularFourth ξ μ s) x).coeff 4 =
      meanFourthTorque μ s x := by
  rw [fourthAngleTorqueJet_coeff _ _ _ _ _ _ (by decide), if_pos rfl,centeredAngularFourth_equation hd]
  change rawFourthTorque ξ μ s x + -(rawFourthTorque ξ μ s x - meanFourthTorque μ s x) = _
  ring

/-- The three previously solved coefficient equations still vanish
after inserting the centered fourth response. -/
theorem fourthAngleTorqueJet_first_three (ξ : Field d N) {μ : ℝ} (hμ : 0 < μ)
    (s : ℝ) (x : Site d N) :
    let p := fourthAngleTorqueJet ξ μ s (pinnedAngularJet ξ μ s) (centeredAngularFourth ξ μ s) x
    p.coeff 1 = 0 ∧ p.coeff 2 = 0 ∧ p.coeff 3 = 0 := by
  dsimp only
  rw [fourthAngleTorqueJet_coeff _ _ _ _ _ _ (by decide : 1 ≤ 4),
    fourthAngleTorqueJet_coeff _ _ _ _ _ _ (by decide : 2 ≤ 4),
    fourthAngleTorqueJet_coeff _ _ _ _ _ _ (by decide : 3 ≤ 4)]
  norm_num
  exact torqueJet_first_three ξ hμ s x

theorem fourthAngleTorqueJet_drift (hd : 0 < d) (ξ : Field d N) (μ s : ℝ) (x : Site d N) :
    (fourthAngleTorqueJet ξ μ s (pinnedAngularJet ξ μ s) (centeredAngularFourth ξ μ s) x).coeff 4 =
      massiveFourthCoefficient d N (μ^2) x * Real.sin (4*s) :=
  (fourthAngleTorqueJet_centered hd ξ μ s x).trans (mean_fourth_torque hd μ s x)

/-- In dimensions at least five the same positive coefficient works for
every angle and every realization of the physical square field. -/
theorem fourthAngleTorqueJet_positive (hd : 5 ≤ d) (μ : ℝ) (x : Site d N) :
    ∃ b : ℝ, 1/(60*(2*d+μ^2)^3) ≤ b ∧ ∀ s (ξ : Field d N),
      (fourthAngleTorqueJet ξ μ s (pinnedAngularJet ξ μ s) (centeredAngularFourth ξ μ s) x).coeff 4 =
        b * Real.sin (4*s) := by
  obtain ⟨b,hb,he⟩ := positive_fourth_torque hd μ x
  exact ⟨b,hb,fun s ξ => (fourthAngleTorqueJet_centered (by omega) ξ μ s x).trans (he s)⟩

end
end RFHeisenberg
