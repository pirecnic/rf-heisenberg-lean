import RFHeisenberg.SquareFieldVariance
import RFHeisenberg.AngularCentering

/-! Fixed-angle fourth corrector in the actual finite pinned box.
Centering changes the constant coefficient of the disorder polynomial. -/
namespace RFHeisenberg
open MeasureTheory MvPolynomial Matrix
noncomputable section
variable {d N : ℕ}

theorem centered_fourth_polynomial (μ s : ℝ) (x : Site d N) :
    ∃ P : MvPolynomial (Site d N × Fin 2) ℝ, P.totalDegree ≤ 4 ∧
      ∀ g : Field d N, evalField P g = centeredAngularFourth g μ s x := by
  classical
  choose P hP h using exists_homogeneous_fourth_torque (d:=d) (N:=N) μ s
  let G := (angularOperator d N μ)⁻¹
  let Q (y : Site d N) := C (G x y)*(P y - C (meanFourthTorque μ s y))
  refine ⟨-(∑ y, Q y),?_,?_⟩
  · rw [totalDegree_neg]
    apply totalDegree_finsetSum_le
    intro y _
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub_C_le ..).trans (hP y).totalDegree_le
  · intro g
    change eval _ (-(∑ y, Q y)) = -(∑ y, G x y*(rawFourthTorque g μ s y-meanFourthTorque μ s y))
    simp only [map_neg,map_sum,Q,map_mul,map_sub,eval_C]
    simp only [evalField] at h
    simp only [h,rawFourthTorque]

theorem centered_fourth_poincare (μ s : ℝ) (x : Site d N) :
    (∫ g, (centeredAngularFourth g μ s x)^2 ∂squareFieldLaw (Site d N) 1) ≤
      ∑ i : Site d N × Fin 2, ∫ g,
        (deriv (fun r => centeredAngularFourth (perturbField g i.1 i.2 r) μ s x) 0)^2
        ∂squareFieldLaw (Site d N) 1 := by
  obtain ⟨P,hP,h⟩ := centered_fourth_polynomial μ s x
  have H := physical_polynomial_poincare P hP
  dsimp only at H
  have eqn (i : Site d N × Fin 2) (g : Field d N) :
      evalField (pderiv i P) g =
        deriv (fun r => centeredAngularFourth (perturbField g i.1 i.2 r) μ s x) 0 := by
    rw [←evalField_perturb_derivative]
    simp only [h]
  simpa only [h,eqn,centeredAngularFourth_mean_zero,sub_zero] using H

theorem centered_fourth_even_moment_comparison (μ s : ℝ) (x : Site d N) (v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, (centeredAngularFourth g μ s x)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^8*(∫ g, (centeredAngularFourth g μ s x)^2 ∂ν))^(v+1) := by
  obtain ⟨P,hP,h⟩ := centered_fourth_polynomial μ s x
  simpa only [h] using square_polynomial_even_moment P 4 hP (by decide) v

end
end RFHeisenberg
