import RFHeisenberg.FaceBilinearSensitivity

/-! # From the relative edge Green estimate to all moments in (NF.6)

The geometric input below is a deterministic inequality for the row of
the physical matrix d₁ G₁. Everything after it refers to the original
square field and the actual conditional integral.
-/
namespace RFHeisenberg
open MeasureTheory Real KilledWalk
noncomputable section
variable {d N : ℕ}

def faceEnvelope (j : ℕ) (s : ℝ) (x y : Site d N) :=
  spatialKernel j (gridSite y-gridSite x)*exp (-s*responseRadius x y)

private theorem faceEnvelope_nonneg (j : ℕ) (s : ℝ) (x y : Site d N) :
    0 ≤ faceEnvelope j s x y := mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le

/-- The constant multiplying the potential moment is uniform in the
box, mass, and face whenever the geometric kernel constant is uniform. -/
theorem face_derivative_decay_from_row (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ s A : ℝ} (F : RelativeFace d N),
    0<μ → μ≤1 → 1≤μ*N → 0≤s → s≤μ/64 → 0≤A →
    (∀ e, |relativeFaceGreen d N μ F e|≤A*faceEnvelope 1 s F.1.1 e.1) →
    ∀ z k, (∫ g, (faceFieldDerivative μ z k F g)^2 ∂squareFieldLaw (Site d N) 1) ≤
      C*A^2*(faceEnvelope 2 s F.1.1 z)^2 := by
  obtain ⟨b,hb,hG⟩ := pinnedIncidence_green_M7 d (by omega)
  obtain ⟨c,hc,hK⟩ := finite_edge_spatial_convolution d (by omega)
  let D := 8*(4*exp 10.4)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨D*(b*c)^2/4,by positivity,?_⟩
  intro N μ s A F hμ hμ₁ hN hs hsμ hA hrow z k
  let x := F.1.1
  let ν := squareFieldLaw (Site d N) 1
  have hcol (e : PinnedEdgeSlot d N) : |gradientColumn μ z e|≤b*faceEnvelope 1 s e.1 z := by
    let off := gridSite z-gridSite e.1
    have H := (hG hμ hμ₁ hN).1 e z
    change |gradientColumn μ z e| ≤ b*(1+‖fun i => (off i:ℝ)‖)^(1-(d:ℝ))*exp (-μ*‖fun i => (off i:ℝ)‖/64) at H
    rw [← gridRadius_eq_norm (by omega)] at H
    have hex : exp (-μ*(gridRadius off:ℝ)/64)≤exp (-s*(gridRadius off:ℝ)) := by
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hsμ (Nat.cast_nonneg (gridRadius off): (0:ℝ)≤_)]
    have hh : (1+(gridRadius off:ℝ))^(1-(d:ℝ))=spatialKernel 1 off := by simp [spatialKernel]
    rw [hh] at H
    apply H.trans
    change (b*spatialKernel 1 off)*_ ≤ b*(spatialKernel 1 off*_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hex (mul_nonneg hb.le (rpow_nonneg (by positivity) _))
  let B := ∑ e, |relativeFaceGreen d N μ F e| * |gradientColumn μ z e|
  have hsum : B≤A*b*c*faceEnvelope 2 s x z := by
    calc
      _ ≤ ∑ e : PinnedEdgeSlot d N, (A*b)*(faceEnvelope 1 s x e.1*faceEnvelope 1 s e.1 z) := by
        apply Finset.sum_le_sum
        intro e _
        exact (mul_le_mul (hrow e) (hcol e) (abs_nonneg _) (mul_nonneg hA (faceEnvelope_nonneg ..))).trans_eq (by dsimp only [x]; ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hK x z s hs) (mul_nonneg hA hb.le)).trans_eq (by unfold faceEnvelope; ring)
  have he := faceFieldDerivative_second_moment hd hμ z k F
  change (∫ g, (2*faceFieldDerivative μ z k F g)^2 ∂ν) ≤ D*B^2 at he
  simp_rw [mul_pow,integral_const_mul] at he
  have hB : 0≤B := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have H := he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hsum 2) hD.le)
  change (∫ g, (faceFieldDerivative μ z k F g)^2 ∂ν) ≤ _
  nlinarith only [H]

theorem spatialKernel_square_row (hd : 5≤d) (x : Site d N) :
    ∑ z : Site d N, (spatialKernel 2 (gridSite z-gridSite x))^2 ≤ ∑' u : Grid d, (spatialKernel 2 u)^2 := by
  let off := fun y : Site d N => gridSite y-gridSite x
  have inj : Function.Injective off := by
    intro a b h
    have hh : gridSite a=gridSite b := sub_left_inj.mp h
    funext i
    apply Fin.ext
    have hi := congrFun hh i
    change ((a i).val:ℤ)=((b i).val:ℤ) at hi
    exact_mod_cast hi
  have H := Summable.tsum_le_tsum_of_inj (f:=fun y => (spatialKernel 2 (off y))^2)
    (g:=fun z => (spatialKernel 2 z)^2) off inj (fun _ _ => sq_nonneg _) (fun _ => le_rfl)
    (hasSum_fintype _).summable (spatialKernel_two_square hd)
  simpa only [tsum_fintype] using H

theorem face_square_moments_from_sensitivity (hd : 5≤d) (μ s C : ℝ) (F : RelativeFace d N)
    (hs : 0≤s) (hC : 0≤C) (H : ∀ z k, (∫ g, (faceFieldDerivative μ z k F g)^2
      ∂squareFieldLaw (Site d N) 1) ≤ C*(faceEnvelope 2 s F.1.1 z)^2) :
    let x := F.1.1
    let S := ∑' u : Grid d,(spatialKernel 2 u)^2
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, (currentFacePotential g μ F)^2 ∂ν) ≤ C*S/3 ∧
    ∀ r : ℕ, (∫ g, (currentFacePotential g μ F-localFacePotential μ F x r g)^2 ∂ν) ≤
       (2*C*S/3)*exp (-(2*s)*r) := by
  let x := F.1.1
  let ν := squareFieldLaw (Site d N) 1
  let K := fun z : Site d N => spatialKernel 2 (gridSite z-gridSite x)
  let S := ∑' u : Grid d,(spatialKernel 2 u)^2
  have hsum : ∑ z,(K z)^2 ≤ S := spatialKernel_square_row hd x
  have single (z : Site d N) (k : Fin 2) {r : ℕ} (hr : r≤responseRadius x z) :
      (∫ g, (faceFieldDerivative μ z k F g)^2 ∂ν) ≤ C*(K z)^2*exp (-(2*s)*r) := by
    have hex : (exp (-s*(responseRadius x z:ℝ)))^2 ≤ exp (-(2*s)*r) := by
      rw [sq,← exp_add,exp_le_exp]
      have hr' : (r:ℝ)≤responseRadius x z := by exact_mod_cast hr
      nlinarith only [mul_le_mul_of_nonneg_left hr' hs]
    refine (H z k).trans ?_
    change C*(K z*exp (-s*(responseRadius x z:ℝ)))^2 ≤ _
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hex (mul_nonneg hC (sq_nonneg _))
  constructor
  · rw [face_variance_from_one_coordinate]
    have H₀ (z) : (∫ g, (faceFieldDerivative μ z 0 F g)^2 ∂ν) ≤ C*(K z)^2 := by
      simpa using single z 0 (Nat.zero_le _)
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => H₀ z) (by norm_num : 0≤(1/3:ℝ))).trans
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hC) (by norm_num)).trans_eq (by ring)
  · intro r
    apply (face_local_square_from_derivatives μ F x r).trans
    have hpt (z : Site d N) :
        (if r<responseRadius x z then ∑ k : Fin 2, ∫ g,(faceFieldDerivative μ z k F g)^2 ∂ν else 0) ≤
        (2*C*exp (-(2*s)*r))*(K z)^2 := by
      split_ifs with h
      · rw [Fin.sum_univ_two]
        exact (add_le_add (single z 0 h.le) (single z 1 h.le)).trans_eq (by ring)
      · positivity
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpt z) (by norm_num : 0≤(1/3:ℝ))).trans
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by norm_num)).trans_eq (by ring)

end
end RFHeisenberg
