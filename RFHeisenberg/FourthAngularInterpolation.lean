import RFHeisenberg.AngularInterpolation
import RFHeisenberg.CenteredFourthPolynomial
import Mathlib.Algebra.MvPolynomial.Monad

/-! Angular interpolation commutes with centering and the pinned inverse.
The pointwise input is the homogeneous quartic of the rotated field. -/
namespace RFHeisenberg
open MeasureTheory MvPolynomial Matrix Real
noncomputable section
variable {d N : ℕ}

private def fieldInFrame (g : Field d N) (s : ℝ) : Field d N := fun x =>
  ![longitudinal g s x,transverse g s x]

private theorem raw_in_frame (g : Field d N) (μ s : ℝ) (x : Site d N) :
    rawFourthTorque (fieldInFrame g s) μ 0 x=rawFourthTorque g μ s x := by
  have hL : longitudinal (fieldInFrame g s) 0=longitudinal g s := by
    funext y;simp [fieldInFrame,longitudinal]
  have hT : transverse (fieldInFrame g s) 0=transverse g s := by
    funext y;simp [fieldInFrame,transverse]
  simp only [rawFourthTorque,torqueJet_fourth,pinnedAngularJet,hL,hT]

theorem angular_raw_fourth_form (g : Field d N) (μ : ℝ) (x : Site d N) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.IsHomogeneous 4 ∧
      ∀ s, eval (![cos s,sin s] : Fin 2 → ℝ) Q=rawFourthTorque g μ s x := by
  obtain ⟨P,hP,h⟩ := exists_homogeneous_fourth_torque μ 0 x
  let f : Site d N × Fin 2 → MvPolynomial (Fin 2) ℝ := fun z =>
    if z.2=0 then C (g z.1 0)*X 0+C (g z.1 1)*X 1 else C (g z.1 1)*X 0-C (g z.1 0)*X 1
  have hf (z) : (f z).IsHomogeneous 1 := by
    dsimp only [f];split
    · exact ((isHomogeneous_X ℝ (0:Fin 2)).C_mul _).add ((isHomogeneous_X ℝ (1:Fin 2)).C_mul _)
    · exact ((isHomogeneous_X ℝ (0:Fin 2)).C_mul _).sub ((isHomogeneous_X ℝ (1:Fin 2)).C_mul _)
  refine ⟨bind₁ f P, hP.aeval f hf,?_⟩
  intro s
  have hf' (z : Site d N × Fin 2) : eval (![cos s,sin s] : Fin 2 → ℝ) (f z) = fieldInFrame g s z.1 z.2 := by
    obtain ⟨y,k⟩ := z
    fin_cases k <;> simp [f,fieldInFrame,longitudinal,transverse] <;> ring
  change eval₂Hom (RingHom.id ℝ) _ (bind₁ f P)=_
  rw [eval₂Hom_bind₁]
  change eval (fun z => eval (![cos s,sin s] : Fin 2 → ℝ) (f z)) P = _
  simp only [hf']
  exact (h (fieldInFrame g s)).trans (raw_in_frame g μ s x)

theorem centered_fourth_angular_interpolation (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ) :
    centeredAngularFourth g μ s x = ∑ i : Fin 5,
      centeredAngularFourth g μ (angularNode i) x*angularCardinal 4 i s := by
  have hraw (v : Field d N) (y : Site d N) (a : ℝ) : rawFourthTorque v μ a y =
      ∑ i : Fin 5, rawFourthTorque v μ (angularNode i) y*angularCardinal 4 i a := by
    obtain ⟨Q,hQ,H⟩ := angular_raw_fourth_form v μ y
    simpa only [H] using angular_interpolation Q hQ a
  have hmean (y : Site d N) : meanFourthTorque μ s y =
      ∑ i : Fin 5, meanFourthTorque μ (angularNode i) y*angularCardinal 4 i s := by
    unfold meanFourthTorque
    conv_lhs => enter [2,v]; rw [hraw v y s]
    rw [integral_finset_sum _ (fun i _ => (rawFourthTorque_integrable μ (angularNode i) y).mul_const _)]
    simp only [integral_mul_const]
  let G := (angularOperator d N μ)⁻¹
  change -(∑ y, G x y*(rawFourthTorque g μ s y-meanFourthTorque μ s y)) =
    ∑ i, (-(∑ y, G x y*(rawFourthTorque g μ (angularNode i) y-meanFourthTorque μ (angularNode i) y)))*angularCardinal 4 i s
  let a (i : Fin 5) (y : Site d N) := rawFourthTorque g μ (angularNode i) y-meanFourthTorque μ (angularNode i) y
  have he (y) : rawFourthTorque g μ s y-meanFourthTorque μ s y =
      ∑ i : Fin 5, a i y*angularCardinal 4 i s := by
    rw [hraw g y s,hmean y,←Finset.sum_sub_distrib]
    simp only [a,sub_mul]
  rw [show (fun y => G x y*(rawFourthTorque g μ s y-meanFourthTorque μ s y)) =
      fun y => ∑ i : Fin 5, G x y*(a i y*angularCardinal 4 i s) from
      funext (fun y => by rw [he,Finset.mul_sum]),Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [neg_mul,Finset.sum_mul,a,mul_assoc]

end
end RFHeisenberg
