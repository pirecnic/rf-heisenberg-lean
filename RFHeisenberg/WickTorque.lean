import RFHeisenberg.QuarticTorqueField
import RFHeisenberg.WickStencil

/-! # Reflection cancellation of the fourth-order isotropic torque

For each angle choose the finite integration formula in the frame whose
first axis is the spin direction. Reflection of its second component
preserves all weights and negates the torque, at each observation site.
-/

namespace RFHeisenberg
open Matrix MvPolynomial MeasureTheory
open scoped Matrix
noncomputable section
variable {d N : ℕ}

private theorem grad_negate (u : Site d N → ℝ) : pinnedGradient (-u) = -pinnedGradient u := by
  rw [← pinnedIncidence_mulVec, Matrix.mulVec_neg, pinnedIncidence_mulVec]

private theorem cubic_negate (u : Site d N → ℝ) : cubicDivergence (-u) = -cubicDivergence u := by
  unfold cubicDivergence
  rw [grad_negate, ← Matrix.mulVec_neg]
  congr 1
  funext e
  change (-pinnedGradient u e)^3 = -(pinnedGradient u e)^3
  ring

theorem fourth_torque_reflection (s μ : ℝ) (ξ η : Field d N)
    (hf : longitudinal η s = longitudinal ξ s)
    (ha : transverse η s = -transverse ξ s) (x : Site d N) :
    (torqueJet η μ s (pinnedAngularJet η μ s) x).coeff 4 =
      -(torqueJet ξ μ s (pinnedAngularJet ξ μ s) x).coeff 4 := by
  let H := pinnedAngularJet ξ μ s
  let H' := pinnedAngularJet η μ s
  let G := (angularOperator d N μ)⁻¹
  have h1 : H'.first = -H.first := by
    change G *ᵥ transverse η s = -(G *ᵥ transverse ξ s)
    rw [ha,Matrix.mulVec_neg]
  have h2 : H'.second = -H.second := by
    change G *ᵥ secondAngularSource (longitudinal η s) H'.first =
      -(G *ᵥ secondAngularSource (longitudinal ξ s) H.first)
    rw [hf,h1,← Matrix.mulVec_neg]
    congr 1
    funext y
    simp [secondAngularSource]
  have h3 : H'.third = -H.third := by
    change G *ᵥ thirdAngularSource μ (longitudinal η s) (transverse η s) H'.first H'.second =
      -(G *ᵥ thirdAngularSource μ (longitudinal ξ s) (transverse ξ s) H.first H.second)
    rw [hf,ha,h1,h2,← Matrix.mulVec_neg]
    congr 1
    funext y
    simp only [thirdAngularSource,cubic_negate,Pi.neg_apply]
    ring
  change (torqueJet η μ s H' x).coeff 4 = -(torqueJet ξ μ s H x).coeff 4
  simp only [torqueJet_fourth,h1,h2,h3,ha,hf,grad_negate,Pi.neg_apply,
    neg_sq,mul_neg,neg_div,neg_neg,Finset.sum_neg_distrib]
  ring

private def wickReflect : WickPair ≃ WickPair :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)

private theorem wickNode_swap (i : Fin 6) : wickNode (Equiv.swap 0 1 i) = -wickNode i := by
  fin_cases i <;> norm_num [wickNode,Equiv.swap_apply_def]

private def wickSampleReflect (ι : Type*) : (ι → WickPair) ≃ (ι → WickPair) :=
  Equiv.piCongrRight (fun _ => wickReflect)

private theorem rotated_axes (s : ℝ) (v : Site d N → WickPair) (x : Site d N) :
    longitudinal (fun y => rotatedWickSite s (v y)) s x = wickNode (v x).1 ∧
    transverse (fun y => rotatedWickSite s (v y)) s x = wickNode (v x).2 := by
  have h := Real.cos_sq_add_sin_sq s
  simp [rotatedWickSite,longitudinal,transverse]
  constructor
  · linear_combination (wickNode (v x).1)*h
  · linear_combination (wickNode (v x).2)*h

theorem wick_torque_zero (μ s : ℝ) (x : Site d N)
    (P : MvPolynomial (Site d N × Fin 2) ℝ) (hP : P.IsHomogeneous 4)
    (hev : ∀ ξ : Field d N, evalField P ξ =
      (torqueJet ξ μ s (pinnedAngularJet ξ μ s) x).coeff 4) :
    wickField P = 0 := by
  classical
  rw [wickField_eq_stencil s P hP]
  let f (v : Site d N → WickPair) := evalField P (fun y => rotatedWickSite s (v y))
  let R := wickSampleReflect (Site d N)
  have hpair (v) : f (R v) = - f v := by
    simp only [f,hev]
    apply fourth_torque_reflection
    · funext y
      rw [(rotated_axes s (R v) y).1,(rotated_axes s v y).1]
      rfl
    · funext y
      rw [(rotated_axes s (R v) y).2,Pi.neg_apply,(rotated_axes s v y).2]
      exact wickNode_swap _
  exact stencilAverage_odd f R hpair

/-- Physical fourth torque expectation in the square disorder, with no
uncomputed Gaussian terms and the same angular jet in every integrand. -/
theorem fourth_torque_square_coordinate_formula (μ s : ℝ) (x : Site d N) :
    let F (ξ : Field d N) := (torqueJet ξ μ s (pinnedAngularJet ξ μ s) x).coeff 4
    (∫ ξ, F ξ ∂squareFieldLaw (Site d N) 1) =
      -(2/15:ℝ) * ∑ i : Site d N × Fin 2, F (coordinateInput i) := by
  obtain ⟨P,hP,hev⟩ := exists_homogeneous_fourth_torque μ s x
  have h := homogeneous_fourth_square_integral P hP
  rw [wick_torque_zero μ s x P hP hev,sub_zero] at h
  simpa only [hev] using h

end
end RFHeisenberg
