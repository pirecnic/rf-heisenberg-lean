import RFHeisenberg.FormalGroundTransform
import RFHeisenberg.FormalTorqueDifferential
import RFHeisenberg.CurrentSensitivity

/-! # The multiplier and the point source for the pinned fourth jet

The identities are for the explicit polynomial coefficients in the physical
box, including at its boundary. No path of nonlinear stationary solutions
is used.
-/

namespace RFHeisenberg
open Polynomial Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

abbrev jetEdgeWeight (P : Site d N → ℝ[X]) (e : PinnedEdgeSlot d N) :=
  jet4 (torqueCos (polynomialLinear (pinnedIncidence d N) P e))

abbrev jetOnsite (μ : ℝ) (f a : Site d N → ℝ) (P : Site d N → ℝ[X]) (x : Site d N) :=
  jet4 (C (μ^2)*torqueCos (P x) + X*(C (a x)*P x + C (f x)*torqueCos (P x)))

def jetAngularOperator (μ : ℝ) (f a : Site d N → ℝ) (P : Site d N → ℝ[X]) :=
  algebraHessian (jetEdgeWeight P) (jetOnsite μ f a P)

theorem jetAngularOperator_apply (μ : ℝ) (f a : Site d N → ℝ) (P W : Site d N → ℝ[X])
    (x : Site d N) : (jetAngularOperator μ f a P *ᵥ (fun y => jet4 (W y))) x =
      jet4 (polynomialHessianApply μ f a P W x) := by
  have hb (e) : algebraGradient (fun y => jet4 (W y)) e =
      jet4 (polynomialLinear (pinnedIncidence d N) W e) := by
    rw [← algebraIncidence_mulVec,polynomialLinear,map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_mul,jet4_const]
    rfl
  rw [jetAngularOperator,algebraHessian_apply]
  simp only [polynomialHessianApply,polynomialLinear,jetEdgeWeight,jetOnsite,transpose_apply,
    map_sum,map_add,map_mul,jet4_const]
  simp only [polynomialLinear,map_sum,map_mul,jet4_const] at hb
  simp only [hb,algebraIncidence,map_apply]

def physicalAngleMultiplier (ξ : Field d N) (μ s : ℝ) (x : Site d N) : FourthJetRing :=
  1 + jet4 (physicalAngularDifferential (fun _ => ξ) id μ s x)

private theorem longitudinal_angle (ξ : Field d N) (s : ℝ) (x : Site d N) :
    HasDerivAt (fun r => longitudinal ξ r x) (transverse ξ s x) s := by
  convert ((Real.hasDerivAt_cos s).const_mul (ξ x 0)).add
    ((Real.hasDerivAt_sin s).const_mul (ξ x 1)) using 1
  unfold transverse
  ring

private theorem transverse_angle (ξ : Field d N) (s : ℝ) (x : Site d N) :
    HasDerivAt (fun r => transverse ξ r x) (-longitudinal ξ s x) s := by
  convert ((Real.hasDerivAt_sin s).const_mul (-ξ x 0)).add
    ((Real.hasDerivAt_cos s).const_mul (ξ x 1)) using 1
  unfold longitudinal
  ring

theorem physical_X2_sin_cancel (ξ : Field d N) (μ s : ℝ) (x : Site d N) (a : ℝ) :
    let p := physicalUncenteredPolynomial ξ μ s x
    jet4 (X^2*C a*(p-torqueSin p)) = 0 := by
  dsimp only
  have h : X ∣ physicalUncenteredPolynomial ξ μ s x := by
    apply X_dvd_iff.mpr
    simp [physicalUncenteredPolynomial,quarticAnglePolynomial,jetPolynomial,coeff_monomial]
  obtain ⟨u,hu⟩ := h
  apply AdjoinRoot.mk_eq_zero.mpr
  refine ⟨C a*C (1/6:ℝ)*u^3,?_⟩
  rw [hu,torqueSin]
  ring

theorem physical_jet_angle_ground (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ)
    (s : ℝ) (x : Site d N) :
    let P := physicalUncenteredPolynomial ξ μ s
    let f := longitudinal ξ s
    let a := transverse ξ s
    (jetAngularOperator μ f a P *ᵥ physicalAngleMultiplier ξ μ s) x =
      algebraPinWeight (jetEdgeWeight P) x + jet4 (C (μ^2)*torqueCos (P x)) +
        jet4 (X*C (a x)*(P x-torqueSin (P x))) := by
  dsimp only
  let P := physicalUncenteredPolynomial ξ μ s
  let f := longitudinal ξ s
  let a := transverse ξ s
  let w := physicalAngularDifferential (fun _ => ξ) id μ s
  have h := physical_jet_linear_equation hd hp (fun _ => ξ) id s
    (fun y k => differentiableAt_const (c := ξ y k)) differentiableAt_id a (fun y => -f y)
    (longitudinal_angle ξ s) (transverse_angle ξ s) x
  change jet4 (polynomialHessianApply μ f a P w x) =
    jet4 (X*(C (-f x)*torqueCos (P x)-C (a x)*torqueSin (P x))) at h
  change (jetAngularOperator μ f a P *ᵥ ((1 : Site d N → FourthJetRing)+(fun y => jet4 (w y)))) x = _
  rw [Matrix.mulVec_add,Pi.add_apply,jetAngularOperator_apply,h]
  change (algebraHessian _ _ *ᵥ 1) x + _ =
    algebraPinWeight (jetEdgeWeight P) x + jet4 (C (μ^2)*torqueCos (P x)) +
      jet4 (X*C (a x)*(P x-torqueSin (P x)))
  rw [algebraHessian_one]
  simp only [jetOnsite,map_add,map_mul,map_neg,map_sub]
  ring

theorem physical_jet_transformed (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ) (s : ℝ) :
    let P := physicalUncenteredPolynomial ξ μ s
    let u := physicalAngleMultiplier ξ μ s
    let f := longitudinal ξ s
    let a := transverse ξ s
    diagonal u * jetAngularOperator μ f a P * diagonal u =
      algebraHessian (algebraConductance (jetEdgeWeight P) u) (fun x =>
        u x * (jet4 (C (μ^2)*torqueCos (P x)) + jet4 (X*C (a x)*(P x-torqueSin (P x))))) := by
  dsimp only
  rw [jetAngularOperator,algebraHessian_ground_transform]
  congr 1
  funext x
  have h := physical_jet_angle_ground hd ξ hp s x
  dsimp only [jetAngularOperator] at h
  rw [h]
  ring

private theorem perturbField_component (ξ : Field d N) (z : Site d N) (k : Fin 2) (y : Site d N) (i : Fin 2) :
    HasDerivAt (fun r => perturbField ξ z k r y i)
      ((if i=k then (if y=z then (1:ℝ) else 0) else 0)) 0 := by
  simpa only [perturbField,id_eq,one_mul] using
    (((hasDerivAt_id (0:ℝ)).mul_const (if i=k then (if y=z then (1:ℝ) else 0) else 0)).const_add (ξ y i))

theorem physical_jet_field_source (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ) (s : ℝ)
    (z : Site d N) (k : Fin 2) :
    let P := physicalUncenteredPolynomial ξ μ s
    let w := physicalAngularDifferential (perturbField ξ z k) (fun _ => s) μ 0
    jetAngularOperator μ (longitudinal ξ s) (transverse ξ s) P *ᵥ (fun y => jet4 (w y)) =
      Pi.single z (jet4 (X*(C (if k=0 then -Real.sin s else Real.cos s)*torqueCos (P z) -
        C (if k=0 then Real.cos s else Real.sin s)*torqueSin (P z)))) := by
  dsimp only
  let η : Field d N := fun y i => if i=k then (if y=z then 1 else 0) else 0
  have hξ (y i) := perturbField_component ξ z k y i
  have hf (y) : HasDerivAt (fun r => longitudinal (perturbField ξ z k r) s y) (longitudinal η s y) 0 :=
    ((hξ y 0).mul_const _).add ((hξ y 1).mul_const _)
  have ha (y) : HasDerivAt (fun r => transverse (perturbField ξ z k r) s y) (transverse η s y) 0 :=
    ((hξ y 0).neg.mul_const _).add ((hξ y 1).mul_const _)
  have hzero : perturbField ξ z k 0 = ξ := by funext y i; simp [perturbField]
  funext x
  rw [jetAngularOperator_apply]
  have h := physical_jet_linear_equation hd hp (perturbField ξ z k) (fun _ => s) 0
    (fun y i => (hξ y i).differentiableAt) (differentiableAt_const _) _ _ hf ha x
  dsimp only at h
  rw [hzero] at h
  rw [h]
  by_cases hz : x=z <;> fin_cases k <;> simp [Pi.single_apply,η,longitudinal,transverse,hz]

end
end RFHeisenberg
