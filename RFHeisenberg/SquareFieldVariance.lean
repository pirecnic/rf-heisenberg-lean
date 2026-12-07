import RFHeisenberg.PhysicalPolynomialVariance

/-! Physical-coordinate variance for cubic and quartic responses. The
product measure on site vectors is identified with the scalar product
measure inside each polynomial integral. -/
namespace RFHeisenberg
open MvPolynomial MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem integral_evalField_flat (P : MvPolynomial (ι × Fin 2) ℝ) :
    (∫ g, evalField P g ∂squareFieldLaw ι 1) =
      ∫ x, eval x P ∂Measure.pi (fun _ : ι × Fin 2 => fieldCoordinateLaw 1) := by
  classical
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  simp_rw [evalField_expansion, eval_eq']
  rw [integral_finset_sum _ (fun e _ => integrable_continuous_square (by norm_num)
    (by unfold fieldMonomial; fun_prop)),
    integral_finset_sum _ (fun e _ => integrable_finite_coordinate_cube (by fun_prop))]
  apply Finset.sum_congr rfl
  intro e _
  rw [integral_const_mul, integral_const_mul, integral_fieldMonomial,
    integral_fintype_prod_eq_prod (fun j (v:ℝ) => v ^ e j)]
  rfl

theorem physical_polynomial_poincare (P : MvPolynomial (ι × Fin 2) ℝ) (hP : P.totalDegree ≤ 4) :
    let ν := squareFieldLaw ι 1
    (∫ g, (evalField P g - ∫ h, evalField P h ∂ν)^2 ∂ν) ≤
      ∑ i, ∫ g, (evalField (pderiv i P) g)^2 ∂ν := by
  classical
  let ν := squareFieldLaw ι 1
  let μ := Measure.pi (fun _ : ι × Fin 2 => fieldCoordinateLaw 1)
  let c := ∫ h, evalField P h ∂ν
  have hcenter := integral_evalField_flat ((P-C c)^2)
  have hc : c = ∫ x, eval x P ∂μ := integral_evalField_flat P
  have hpow (i) := integral_evalField_flat ((pderiv i P)^2)
  simp only [evalField,map_pow,map_sub,eval_C] at hcenter hpow
  change (∫ g, (evalField P g-c)^2 ∂ν) ≤ _
  rw [show (∫ g, (evalField P g-c)^2 ∂ν) = ∫ x, (eval x P-c)^2 ∂μ from hcenter,hc]
  exact (flat_polynomial_variance P hP).trans_eq
    (Finset.sum_congr rfl (fun i _ => (hpow i).symm))

theorem evalField_perturb_derivative {d N : ℕ} (P : MvPolynomial (Site d N × Fin 2) ℝ)
    (g : Field d N) (z : Site d N) (k : Fin 2) :
    deriv (fun r => evalField P (perturbField g z k r)) 0 = evalField (pderiv (z,k) P) g := by
  classical
  let u := fun i : Site d N × Fin 2 => g i.1 i.2
  have hx (r : ℝ) : (fun i : Site d N × Fin 2 => perturbField g z k r i.1 i.2) =
      Function.update u (z,k) (g z k+r) := by
    funext ⟨y,j⟩
    by_cases hz : y=z <;> by_cases hk : j=k <;> simp [u,perturbField,hz,hk,Function.update_apply]
  have ht := (polynomial_coordinate_hasDerivAt P u (z,k) (g z k+0)).comp (0:ℝ)
    (by simpa using (hasDerivAt_id (0:ℝ)).const_add (g z k) :
      HasDerivAt (fun r : ℝ => g z k+r) 1 0)
  have hup : Function.update u (z,k) (g z k) = u := Function.update_eq_self ..
  unfold evalField
  simp_rw [hx]
  simpa only [Function.comp_def,mul_one,add_zero,hup,u] using ht.deriv

/-- A homogeneous cubic has zero field mean also in a box touching pins.
The square law's independent, symmetric scalar coordinates suffice. -/
theorem cubic_square_mean_zero (P : MvPolynomial (ι × Fin 2) ℝ) (hP : P.IsHomogeneous 3) :
    (∫ g, evalField P g ∂squareFieldLaw ι 1) = 0 := by
  classical
  simp_rw [evalField_expansion]
  rw [integral_finset_sum _ (fun e _ => integrable_continuous_square (by norm_num)
    (by unfold fieldMonomial; fun_prop))]
  apply Finset.sum_eq_zero
  intro e he
  have hd : ∑ j, e j = 3 := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hn
    exact (Finsupp.mem_support_iff.mp he) (hP.coeff_eq_zero hn)
  obtain ⟨j,hj⟩ : ∃ j, ¬ Even (e j) := by
    by_contra! h
    have heven : Even (∑ j, e j) := Finset.even_sum (fun i => e i) (fun i _ => h i)
    rw [hd] at heven
    exact (by decide : ¬Even (3:ℕ)) heven
  have hle := Finset.single_le_sum (s:=Finset.univ) (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ j)
  rw [hd] at hle
  have hj' : e j = 1 ∨ e j = 3 := by rw [Nat.even_iff] at hj;omega
  rw [integral_const_mul,integral_fieldMonomial,Finset.prod_eq_zero (Finset.mem_univ j) ?_,mul_zero]
  rcases hj' with h|h <;> rw [h,scalarMoment,integral_pow_fieldCoordinateLaw (by norm_num)] <;> norm_num

end
end RFHeisenberg
