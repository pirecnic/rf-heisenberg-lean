import RFHeisenberg.PolynomialMomentLift
import RFHeisenberg.HomogeneousField

/-! # Moment comparison under the exact physical, nested square-field law -/

namespace RFHeisenberg
open MeasureTheory MvPolynomial ProductVariance
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- The finite flat cube reproduces the nested square-field polynomial
integral. Monomial factorization includes both Cartesian coordinates. -/
theorem square_polynomial_flat (P : MvPolynomial (ι × Fin 2) ℝ) {n : ℕ}
    (e : ι × Fin 2 ≃ Fin n) :
    (∫ g, evalField P g ∂squareFieldLaw ι 1) =
      ∫ x, eval x (rename e P) ∂productLaw (fieldCoordinateLaw 1) n := by
  classical
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  simp_rw [evalField_expansion,eval_rename,eval_eq']
  rw [integral_finset_sum _ (fun a _ => integrable_continuous_square (by norm_num)
    (by unfold fieldMonomial; fun_prop))]
  rw [integral_finset_sum _ (fun a _ => continuous_cube_integrable (by unfold Function.comp; fun_prop))]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [integral_const_mul,integral_fieldMonomial]
  congr 1
  have hp (x : Fin n → ℝ) : (∏ j, (x ∘ e) j ^ a j) = ∏ i, x i ^ a (e.symm i) := by
    simpa using e.prod_comp (fun i => x i ^ a (e.symm i))
  simp_rw [hp]
  rw [productLaw,integral_fintype_prod_eq_prod (fun i (z:ℝ) => z^(a (e.symm i)))]
  simpa [scalarMoment] using e.prod_comp (fun i => scalarMoment (a (e.symm i)))

theorem square_polynomial_flat_pow (P : MvPolynomial (ι × Fin 2) ℝ) {n : ℕ}
    (e : ι × Fin 2 ≃ Fin n) (k : ℕ) :
    (∫ g, (evalField P g)^k ∂squareFieldLaw ι 1) =
      ∫ x, (eval x (rename e P))^k ∂productLaw (fieldCoordinateLaw 1) n := by
  simpa [evalField] using square_polynomial_flat (P^k) e

theorem square_polynomial_even_moment (P : MvPolynomial (ι × Fin 2) ℝ) (k : ℕ)
    (hd : P.totalDegree ≤ k) (hk : k ≤ 4) (v : ℕ) :
    let ν := squareFieldLaw ι 1
    (∫ g, (evalField P g)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^(2*k) * ∫ g, (evalField P g)^2 ∂ν)^(v+1) := by
  classical
  let e := Fintype.equivFin (ι × Fin 2)
  let Q := rename e P
  have hQ : Q.totalDegree ≤ k := (totalDegree_rename_le e P).trans hd
  have hρ := (one_le_inv₀ (coordinateDamping_pos v)).mpr (coordinateDamping_le_one v)
  dsimp only
  rw [square_polynomial_flat_pow P e,square_polynomial_flat_pow P e]
  apply (polynomial_even_moment Q (hQ.trans hk) v).trans
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _)))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ (by omega)) (integral_nonneg (fun _ => sq_nonneg _))

end
end RFHeisenberg
