import RFHeisenberg.PhysicalJetHessian
import RFHeisenberg.JetResidue

/-! # Green representation for the field derivative of the physical angle jet

The constant matrix is the invertible pinned massive Laplacian. This
supplies invertibility of the transformed matrix in the finite jet ring.
-/

namespace RFHeisenberg
open Polynomial Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

private theorem physical_constant_zero (ξ : Field d N) (μ s : ℝ) (x : Site d N) :
    (physicalUncenteredPolynomial ξ μ s x).coeff 0=0 := by
  simp [physicalUncenteredPolynomial,quarticAnglePolynomial,jetPolynomial,coeff_monomial]

private theorem physical_differential_constant_zero (ξ : ℝ → Field d N) (s : ℝ → ℝ)
    (μ t : ℝ) (x : Site d N) : (physicalAngularDifferential ξ s μ t x).coeff 0=0 := by
  simp [physicalAngularDifferential,jetPolynomial,coeff_monomial]

theorem physical_multiplier_residue (ξ : Field d N) (μ s : ℝ) (x : Site d N) :
    jetResidue (physicalAngleMultiplier ξ μ s x)=1 := by
  rw [physicalAngleMultiplier,map_add,map_one,jetResidue_apply_jet4,physical_differential_constant_zero,add_zero]

private theorem torqueCos_constant_zero_input (p : ℝ[X]) (hp : p.coeff 0=0) :
    (torqueCos p).coeff 0=1 := by
  simp [torqueCos,pow_two,mul_coeff_zero,hp]

theorem physical_jet_base_operator (ξ : Field d N) (μ s : ℝ) :
    (jetAngularOperator μ (longitudinal ξ s) (transverse ξ s) (physicalUncenteredPolynomial ξ μ s)).map
      jetResidue = angularOperator d N μ := by
  let P := physicalUncenteredPolynomial ξ μ s
  have hb (e : PinnedEdgeSlot d N) : jetResidue (jetEdgeWeight P e)=1 := by
    rw [jetEdgeWeight,jetResidue_apply_jet4]
    apply torqueCos_constant_zero_input
    simp [polynomialLinear,finset_sum_coeff,P,physical_constant_zero]
  have hc (x : Site d N) : jetResidue (jetOnsite μ (longitudinal ξ s) (transverse ξ s) P x)=μ^2 := by
    rw [jetOnsite,jetResidue_apply_jet4]
    simp only [coeff_add,mul_coeff_zero,coeff_C_zero,coeff_X_zero,zero_mul,add_zero,
      torqueCos_constant_zero_input _ (physical_constant_zero ξ μ s x),mul_one,P]
  change (algebraHessian (jetEdgeWeight P) (jetOnsite μ (longitudinal ξ s) (transverse ξ s) P)).map
    jetResidue = _
  have hm (a : PinnedEdgeSlot d N → FourthJetRing) (c : Site d N → FourthJetRing) :
      (algebraHessian a c).map jetResidue =
        pinnedAngularHessian (fun e => jetResidue (a e)) (fun y => jetResidue (c y)) := by
    ext x y
    simp only [algebraHessian,pinnedAngularHessian,Matrix.map_apply,Matrix.add_apply,
      Matrix.mul_apply,Matrix.transpose_apply,map_add,map_sum,map_mul,algebraIncidence,
      Matrix.diagonal_apply,apply_ite,jetResidue_constant,map_zero]
    split_ifs <;> rfl
  rw [hm]
  simp only [hb,hc,pinnedAngularHessian,Matrix.diagonal_one,Matrix.mul_one,angularOperator_eq,pinnedLaplacian,
    Matrix.smul_one_eq_diagonal]

def physicalJetMassMatrix (ξ : Field d N) (μ s : ℝ) :=
  let P := physicalUncenteredPolynomial ξ μ s
  let u := physicalAngleMultiplier ξ μ s
  diagonal u * jetAngularOperator μ (longitudinal ξ s) (transverse ξ s) P * diagonal u

theorem physicalJetMass_residue (ξ : Field d N) (μ s : ℝ) :
    (physicalJetMassMatrix ξ μ s).map jetResidue = angularOperator d N μ := by
  have hu : (diagonal (physicalAngleMultiplier ξ μ s)).map jetResidue=1 := by
    rw [Matrix.diagonal_map (map_zero jetResidue)]
    change diagonal (fun x => jetResidue (physicalAngleMultiplier ξ μ s x)) = _
    simp only [physical_multiplier_residue,Matrix.diagonal_one]
  simp only [physicalJetMassMatrix,Matrix.map_mul,hu,physical_jet_base_operator,Matrix.one_mul,Matrix.mul_one]

theorem physicalJetMass_det (hd : 0 < d) (ξ : Field d N) (μ s : ℝ) :
    IsUnit (physicalJetMassMatrix ξ μ s).det := by
  apply jet_isUnit_det
  rw [physicalJetMass_residue,angularOperator_eq]
  exact ((pinnedLaplacian_posDef hd).add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg μ))).det_pos.ne'

theorem physical_jet_green_response (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ) (s : ℝ)
    (z x : Site d N) (k : Fin 2) :
    let P := physicalUncenteredPolynomial ξ μ s
    let u := physicalAngleMultiplier ξ μ s
    let w := physicalAngularDifferential (perturbField ξ z k) (fun _ => s) μ 0
    let b := jet4 (X*(C (if k=0 then -Real.sin s else Real.cos s)*torqueCos (P z) -
      C (if k=0 then Real.cos s else Real.sin s)*torqueSin (P z)))
    jet4 (w x) = b*u x*u z*(physicalJetMassMatrix ξ μ s)⁻¹ x z := by
  let P := physicalUncenteredPolynomial ξ μ s
  let u := physicalAngleMultiplier ξ μ s
  let D := diagonal u
  let L := jetAngularOperator μ (longitudinal ξ s) (transverse ξ s) P
  let K := physicalJetMassMatrix ξ μ s
  let w := fun y => jet4 (physicalAngularDifferential (perturbField ξ z k) (fun _ => s) μ 0 y)
  let b := jet4 (X*(C (if k=0 then -Real.sin s else Real.cos s)*torqueCos (P z) -
    C (if k=0 then Real.cos s else Real.sin s)*torqueSin (P z)))
  have hK : D*L*D=K := rfl
  have hdet := physicalJetMass_det hd ξ μ s
  have hdet' : IsUnit ((D*L*D).det) := hdet
  rw [Matrix.det_mul] at hdet'
  have hD : IsUnit D.det := isUnit_of_mul_isUnit_right hdet'
  have hcancel : D*K⁻¹*D*L = 1 := by
    have he : (D*K⁻¹*D*L)*D = D := by
      calc
        _ = D*(K⁻¹*(D*L*D)) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hK,Matrix.nonsing_inv_mul K hdet,Matrix.mul_one]
    calc
      D*K⁻¹*D*L = (D*K⁻¹*D*L)*D*D⁻¹ := (Matrix.mul_nonsing_inv_cancel_right D _ hD).symm
      _ = 1 := by rw [he,Matrix.mul_nonsing_inv D hD]
  have hs : L *ᵥ w=Pi.single z b := physical_jet_field_source hd ξ hp s z k
  have hw : w=(D*K⁻¹*D)*ᵥ Pi.single z b := by
    rw [← hs,Matrix.mulVec_mulVec,hcancel,Matrix.one_mulVec]
  have hx := congrFun hw x
  rw [Matrix.mulVec_single] at hx
  change w x = (D*K⁻¹*D) x z * b at hx
  change w x = b*u x*u z*K⁻¹ x z
  simpa only [D,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm,mul_left_comm,mul_assoc] using hx

end
end RFHeisenberg
