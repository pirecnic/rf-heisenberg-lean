import RFHeisenberg.ConditionalFieldVariance
import RFHeisenberg.ResponseAngularMoments

/-! Radius-r conditional expectations of the physical cubic and centered
fourth coefficients. The exterior gradient sum retains the mass exponential. -/
namespace RFHeisenberg
open MeasureTheory Real MvPolynomial KilledWalk
noncomputable section
variable {d N : ℕ}

def higherReadError (j : ℕ) (μ s : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) :=
  physicalResponseOfOrder g μ s j x -
    ∫ h, physicalResponseOfOrder (readBallField x r g h) μ s j x ∂squareFieldLaw (Site d N) 1

private def Sread (x : Site d N) (r : ℕ) := Finset.univ.filter (fun z => responseRadius x z≤r)

private theorem read_field_eq (x : Site d N) (r : ℕ) (g h : Field d N) :
    partialField (Sread x r) g h=readBallField x r g h := by
  funext y;simp [partialField,Sread,readBallField]

private theorem response_poly {j : ℕ} (hj : j=3 ∨ j=4) (μ s : ℝ) (x : Site d N) :
    ∃ P : MvPolynomial (Site d N × Fin 2) ℝ, P.totalDegree≤j ∧
      ∀ g, evalField P g=physicalResponseOfOrder g μ s j x := by
  rcases hj with rfl|rfl
  · obtain ⟨P,hP,H⟩ := exists_homogeneous_angular_third μ s x
    exact ⟨P,hP.totalDegree_le,H⟩
  · exact centered_fourth_polynomial μ s x

theorem higherReadError_polynomial {j : ℕ} (hj : j=3 ∨ j=4) (μ s : ℝ) (x : Site d N) (r : ℕ) :
    ∃ Q : MvPolynomial (Site d N × Fin 2) ℝ, Q.totalDegree≤j ∧
      ∀ g, evalField Q g=higherReadError j μ s x r g := by
  obtain ⟨P,hP,H⟩ := response_poly hj μ s x
  obtain ⟨Q,hQ,K⟩ := readBall_polynomial (Sread x r) P
  exact ⟨Q,hQ.trans hP,fun g => by simpa only [H,read_field_eq,higherReadError] using K g⟩

theorem higherReadError_square (d j : ℕ) (hd : 5≤d) (hj : j=3 ∨ j=4) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
    ∀ (s : ℝ) (x : Site d N) (r : ℕ),
      (exp (μ/256*r))^2 * (∫ g, (higherReadError j μ s x r g)^2 ∂squareFieldLaw (Site d N) 1) ≤ C := by
  have H : ∃ A : ℝ, 0<A ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : ℝ) (z x : Site d N) (k : Fin 2),
      ResponseSquareBudget (fun g => deriv (fun a => physicalResponseOfOrder (perturbField g z k a) μ s j x) 0)
        (A*envelopeAt (coordinateSensitivityEnvelope d j) (μ/256) x z) := by
    rcases hj with rfl|rfl
    · exact physical_third_sensitivity_M8 d hd
    · exact physical_fourth_sensitivity_M8 d hd
  obtain ⟨A,hA,H⟩ := H
  let S := ∑' z : Grid d, (coordinateSensitivityEnvelope d j z)^2
  have hS : 0≤S := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨2*(A^2*S),by positivity,?_⟩
  intro N μ hμ h₁ hN s x r
  let F := coordinateSensitivityEnvelope d j
  let q := μ/256
  let B (z : Site d N) := A*envelopeAt F q x z
  let ν := squareFieldLaw (Site d N) 1
  let D := Sread x r
  let k := exp (q*r)
  have hj' : j≤4 := by omega
  obtain ⟨P,hP,h⟩ := response_poly hj μ s x
  have Hvar := physical_conditional_poincare D P (hP.trans hj')
  dsimp only at Hvar
  simp only [h,read_field_eq,D] at Hvar
  have hpow (i : Site d N × Fin 2) : (∫ g, (evalField (pderiv i P) g)^2 ∂ν) ≤ B i.1 ^2 := by
    obtain ⟨z,u⟩ := i
    have H' := (H hμ h₁ hN s z x u).moment
    have he (g : Field d N) : evalField (pderiv (z,u) P) g = deriv
          (fun a => physicalResponseOfOrder (perturbField g z u a) μ s j x) 0 := by
      rw [← evalField_perturb_derivative];simp only [h]
    simpa only [he,sq_abs] using H'
  have hs (i : Site d N × Fin 2) :
      k^2*(if i.1 ∈ D then 0 else ∫ g, (evalField (pderiv i P) g)^2 ∂ν) ≤
        if r<responseRadius x i.1 then (k*B i.1)^2 else 0 := by
    by_cases hr : responseRadius x i.1≤r
    · simp [D,Sread,hr,not_lt.mpr hr]
    · simp only [D,Sread,Finset.mem_filter,Finset.mem_univ,true_and,hr,if_false,lt_of_not_ge hr,if_true,mul_pow]
      exact mul_le_mul_of_nonneg_left (hpow i) (sq_nonneg _)
  have env (y : Site d N) : |B y|≤ A*exp (-q*gridRadius (gridSite y-gridSite x))*F (gridSite y-gridSite x) := by
    have hpos : 0≤F (gridSite y-gridSite x) := coordinateSensitivityEnvelope_nonneg .. 
    rw [abs_of_nonneg (show 0≤B y from mul_nonneg hA.le (mul_nonneg hpos (exp_pos _).le))]
    dsimp [B,envelopeAt,responseRadius]
    exact le_of_eq (by ring)
  have htail := sensitivity_exterior_square hd hj' x q (by dsimp [q];positivity) r B A hA.le env
  apply (mul_le_mul_of_nonneg_left Hvar (sq_nonneg k)).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)).trans
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ)≤2)

theorem higherReadError_even_moment (d j : ℕ) (hd : 5≤d) (hj : j=3 ∨ j=4) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
    ∀ (s : ℝ) (x : Site d N) (r : ℕ),
      ∫ g, (exp (μ/256*r)*higherReadError j μ s x r g)^(2*v+2) ∂squareFieldLaw (Site d N) 1 ≤ C := by
  obtain ⟨A,hA,H⟩ := higherReadError_square d j hd hj
  let b := (coordinateDamping v)⁻¹^(2*j)
  have hb : 0≤b := pow_nonneg (inv_nonneg.mpr (coordinateDamping_pos v).le) _
  refine ⟨(b*A)^(v+1),by positivity,?_⟩
  intro N μ hμ h₁ hN s x r
  obtain ⟨P,hP,h⟩ := higherReadError_polynomial hj μ s x r
  let k := exp (μ/256*r)
  let Q := C k*P
  have hQ : Q.totalDegree≤j := (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add];exact hP)
  have he (g) : evalField Q g=k*higherReadError j μ s x r g := by
    change eval _ (C k*P)=_;rw [map_mul,eval_C];exact congrArg (k*·) (h g)
  have Hmom := square_polynomial_even_moment Q j hQ (by omega) v
  dsimp only at Hmom
  simp only [he] at Hmom
  apply Hmom.trans
  apply pow_le_pow_left₀ (mul_nonneg hb (integral_nonneg (fun _ => sq_nonneg _)))
  apply mul_le_mul_of_nonneg_left _ hb
  simp only [mul_pow,integral_const_mul]
  exact H hμ h₁ hN s x r

end
end RFHeisenberg
