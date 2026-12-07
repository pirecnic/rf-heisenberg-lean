import RFHeisenberg.PhysicalJetGreen
import RFHeisenberg.JetMatrixCoefficients

/-! # Physical mass and edge insertions through cubic order

Only these coefficients occur inside the Green kernel in the field
derivative through order four, because the point source starts at order one.
-/
namespace RFHeisenberg
open Polynomial Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def physicalEdgeInsertion (ξ : Field d N) (μ s : ℝ) :=
  algebraConductance (jetEdgeWeight (physicalUncenteredPolynomial ξ μ s))
    (physicalAngleMultiplier ξ μ s)

def physicalMassInsertion (ξ : Field d N) (μ s : ℝ) (x : Site d N) :=
  physicalAngleMultiplier ξ μ s x * jet4 (torqueCos (physicalUncenteredPolynomial ξ μ s x))

def physicalInsertionCoefficient (ξ : Field d N) (μ s : ℝ) (n : ℕ) : AngularMassSlot d N → ℝ :=
  Sum.elim (fun e => jetCoefficient n (physicalEdgeInsertion ξ μ s e))
    (fun x => jetCoefficient n (physicalMassInsertion ξ μ s x))

private theorem coefficient_C_mul (r : ℝ) (v : FourthJetRing) {n : ℕ} (hn : n<5) :
    jetCoefficient n (algebraMap ℝ FourthJetRing r * v) = r * jetCoefficient n v := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective v
  change jetCoefficient n (algebraMap _ _ r * jet4 p)=r*jetCoefficient n (jet4 p)
  rw [← jet4_const,← map_mul,jetCoefficient_mk _ hn,coeff_C_mul,jetCoefficient_mk _ hn]

private theorem coefficient_add (a b : FourthJetRing) (n : ℕ) :
    jetCoefficient n (a+b)=jetCoefficient n a + jetCoefficient n b := by
  unfold jetCoefficient
  rw [map_add,coeff_add]

private theorem coefficient_sum {ι : Type*} [Fintype ι] (a : ι → FourthJetRing) (n : ℕ) :
    jetCoefficient n (∑ i, a i) = ∑ i, jetCoefficient n (a i) := by
  unfold jetCoefficient
  rw [map_sum,finset_sum_coeff]

theorem jetCoefficient_pin_form (a : PinnedEdgeSlot d N → FourthJetRing)
    (c : Site d N → FourthJetRing) {n : ℕ} (hn : n<5) :
    jetMatrixCoefficient n (algebraHessian a c) =
      pinnedAngularHessian (fun e => jetCoefficient n (a e)) (fun x => jetCoefficient n (c x)) := by
  ext x y
  simp only [jetMatrixCoefficient,Matrix.map_apply,algebraHessian,pinnedAngularHessian,Matrix.add_apply,
    coefficient_add,Matrix.mul_apply,Matrix.transpose_apply,coefficient_sum,algebraIncidence]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    rw [mul_comm _ (algebraMap ℝ FourthJetRing _),coefficient_C_mul _ _ hn,coefficient_sum]
    rw [mul_comm (pinnedIncidence d N e y)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [coefficient_C_mul _ _ hn,Matrix.diagonal_apply,Matrix.diagonal_apply]
    split_ifs <;> simp [jetCoefficient]
  · by_cases h : x=y <;> simp [Matrix.diagonal_apply,h,jetCoefficient]

private theorem jetCoefficient_fourth_multiple (v : FourthJetRing) {n : ℕ} (hn : n<4) :
    jetCoefficient n ((jet4 X)^4*v)=0 := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective v
  change jetCoefficient n ((jet4 X)^4*jet4 p)=0
  rw [← map_pow,← map_mul,jetCoefficient_mk _ (by omega)]
  exact (X_pow_dvd_iff.mp (dvd_mul_right ((X:ℝ[X])^4) p)) _ hn

/-- The fourth-order diagonal remainder in the differentiated Taylor
polynomial has no contribution to any of the three inverse insertions. -/
theorem physicalJetMass_coeff (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ)
    (s : ℝ) {n : ℕ} (hn : n<4) :
    jetMatrixCoefficient n (physicalJetMassMatrix ξ μ s) =
      angularInsertion μ (physicalInsertionCoefficient ξ μ s n) := by
  let P := physicalUncenteredPolynomial ξ μ s
  let u := physicalAngleMultiplier ξ μ s
  let a := transverse ξ s
  have he (x) : jetCoefficient n (u x * jet4 (X*C (a x)*(P x-torqueSin (P x))))=0 := by
    have h : X ∣ P x := X_dvd_iff.mpr (by
      simp [P,physicalUncenteredPolynomial,quarticAnglePolynomial,jetPolynomial,coeff_monomial])
    obtain ⟨p,hp'⟩ := h
    have eq : X*C (a x)*(P x-torqueSin (P x)) = X^4*(C (a x)*C (1/6:ℝ)*p^3) := by
      rw [hp',torqueSin]; ring
    rw [eq,map_mul,map_pow,mul_left_comm]
    exact jetCoefficient_fourth_multiple _ hn
  unfold physicalJetMassMatrix
  rw [physical_jet_transformed hd ξ hp,jetCoefficient_pin_form _ _ (by omega)]
  unfold angularInsertion physicalInsertionCoefficient
  rw [angularMassGradient_form]
  congr 1
  funext x
  change jetCoefficient n (u x * (jet4 (C (μ^2)*torqueCos (P x)) +
    jet4 (X*C (a x)*(P x-torqueSin (P x))))) = μ^2 * jetCoefficient n (u x*jet4 (torqueCos (P x)))
  rw [mul_add,coefficient_add,he,add_zero,map_mul,jet4_const,mul_left_comm,coefficient_C_mul _ _ (by omega)]

theorem physical_inverse_insertions (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ) (s : ℝ) :
    let G := (angularOperator d N μ)⁻¹
    let Cj := fun n => angularInsertion μ (physicalInsertionCoefficient ξ μ s n)
    let K := (physicalJetMassMatrix ξ μ s)⁻¹
    jetMatrixCoefficient 1 K=inverseFirst G (Cj 1) ∧
    jetMatrixCoefficient 2 K=inverseSecond G (Cj 1) (Cj 2) ∧
    jetMatrixCoefficient 3 K=inverseThird G (Cj 1) (Cj 2) (Cj 3) := by
  have hd' : ((physicalJetMassMatrix ξ μ s).map jetResidue).det≠0 := by
    rw [physicalJetMass_residue,angularOperator_eq]
    exact ((pinnedLaplacian_posDef hd).add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg μ))).det_pos.ne'
  have h := jet_inverse_coefficients _ hd'
  dsimp only at h ⊢
  simpa only [physicalJetMass_residue,physicalJetMass_coeff hd ξ hp s (by decide : 1<4),
    physicalJetMass_coeff hd ξ hp s (by decide : 2<4),
    physicalJetMass_coeff hd ξ hp s (by decide : 3<4)] using h

end
end RFHeisenberg
