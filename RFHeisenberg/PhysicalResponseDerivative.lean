import RFHeisenberg.PhysicalJetInsertions

/-! # Actual single-coordinate derivatives through the centered fourth response

The end factors include both multipliers and the tangential source at its
physical site. The three inverse coefficients contain only edge and mass
insertions of lower-order responses.
-/
namespace RFHeisenberg
open Polynomial Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def jetResponseEnds (ξ : Field d N) (μ s : ℝ) (z x : Site d N) (k : Fin 2) :=
  let P := physicalUncenteredPolynomial ξ μ s
  jet4 (C (if k=0 then -Real.sin s else Real.cos s)*torqueCos (P z) -
    C (if k=0 then Real.cos s else Real.sin s)*torqueSin (P z)) *
      physicalAngleMultiplier ξ μ s x * physicalAngleMultiplier ξ μ s z

def physicalResponseOfOrder (g : Field d N) (μ s : ℝ) (j : ℕ) (x : Site d N) : ℝ :=
  match j with
  | 1 => (pinnedAngularJet g μ s).first x
  | 2 => (pinnedAngularJet g μ s).second x
  | 3 => (pinnedAngularJet g μ s).third x
  | 4 => centeredAngularFourth g μ s x
  | _ => 0

theorem jetResponseEnds_decomposition (hd : 0<d) (ξ : Field d N) {μ : ℝ} (hp : 0<μ)
    (s : ℝ) (z x : Site d N) (k : Fin 2) :
    jet4 (physicalAngularDifferential (perturbField ξ z k) (fun _ => s) μ 0 x) =
      jet4 X*(jetResponseEnds ξ μ s z x k*(physicalJetMassMatrix ξ μ s)⁻¹ x z) := by
  rw [physical_jet_green_response hd ξ hp]
  simp only [jetResponseEnds,map_mul]
  ring

theorem jetCoefficient_X_mul {j : ℕ} (hj : j<4) (a : FourthJetRing) :
    jetCoefficient (j+1) (jet4 X*a) = jetCoefficient j a := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  change jetCoefficient (j+1) (jet4 X*jet4 p) = jetCoefficient j (jet4 p)
  rw [← map_mul,jetCoefficient_mk _ (by omega),jetCoefficient_mk _ (by omega),coeff_X_mul]

theorem centered_fourth_field_derivative (g : Field d N) (μ s : ℝ) (z x : Site d N) (k : Fin 2) :
    deriv (fun r => centeredAngularFourth (perturbField g z k r) μ s x) 0 =
      deriv (fun r => uncenteredAngularFourth (perturbField g z k r) μ s x) 0 := by
  simp_rw [centeredAngularFourth_split,Pi.add_apply,deriv_add_const]

private theorem actual_derivative_coefficient (g : Field d N) (μ s : ℝ) (z x : Site d N)
    (k : Fin 2) {j : ℕ} (hj : j<4) :
    (physicalAngularDifferential (perturbField g z k) (fun _ => s) μ 0 x).coeff (j+1) =
      deriv (fun r => physicalResponseOfOrder (perturbField g z k r) μ s (j+1) x) 0 := by
  interval_cases j <;> simp [physicalAngularDifferential,jetPolynomial,coeff_monomial,
    physicalResponseOfOrder,centered_fourth_field_derivative]

theorem physical_response_coordinate_coefficient (hd : 0<d) (g : Field d N) {μ : ℝ} (hp : 0<μ)
    (s : ℝ) (z x : Site d N) (k : Fin 2) (j : ℕ) (hj : j<4) :
    deriv (fun r => physicalResponseOfOrder (perturbField g z k r) μ s (j+1) x) 0 =
      ∑ i ∈ Finset.range (j+1), jetCoefficient i (jetResponseEnds g μ s z x k) *
        jetMatrixCoefficient (j-i) (physicalJetMassMatrix g μ s)⁻¹ x z := by
  have he := congrArg (jetCoefficient (j+1)) (jetResponseEnds_decomposition hd g hp s z x k)
  rw [jetCoefficient_mk _ (by omega),actual_derivative_coefficient _ _ _ _ _ _ hj,
    jetCoefficient_X_mul hj,jetCoefficient_mul (by omega : j<5),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i l => jetCoefficient i (jetResponseEnds g μ s z x k) *
        jetCoefficient l ((physicalJetMassMatrix g μ s)⁻¹ x z))] at he
  exact he

/-- Explicit three-term derivative of H₃. In particular the two matrix
terms have one and two diagonal insertions, with the exact signs. -/
theorem physical_third_coordinate (hd : 0<d) (g : Field d N) {μ : ℝ} (hp : 0<μ)
    (s : ℝ) (z x : Site d N) (k : Fin 2) :
    let G := (angularOperator d N μ)⁻¹
    let Cj := fun n => angularInsertion μ (physicalInsertionCoefficient g μ s n)
    let E := fun j => jetCoefficient j (jetResponseEnds g μ s z x k)
    deriv (fun r => (pinnedAngularJet (perturbField g z k r) μ s).third x) 0 =
      E 0*(G*Cj 1*G*Cj 1*G-G*Cj 2*G) x z + E 1* (-(G*Cj 1*G)) x z + E 2*G x z := by
  have h := physical_response_coordinate_coefficient hd g hp s z x k 2 (by decide)
  obtain ⟨h₁,h₂,_⟩ := physical_inverse_insertions hd g hp s
  have hdet : ((physicalJetMassMatrix g μ s).map jetResidue).det≠0 := by
    rw [physicalJetMass_residue,angularOperator_eq]
    exact ((pinnedLaplacian_posDef hd).add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg μ))).det_pos.ne'
  have hzero := congrFun (congrFun (jet_inverse_residue _ hdet) x) z
  rw [physicalJetMass_residue] at hzero
  change jetResidue ((physicalJetMassMatrix g μ s)⁻¹ x z) = _ at hzero
  have hword := (inverse_jet_words (angularOperator d N μ)⁻¹
    (angularInsertion μ (physicalInsertionCoefficient g μ s 1))
    (angularInsertion μ (physicalInsertionCoefficient g μ s 2)) 0).1
  simpa [Finset.sum_range_succ,physicalResponseOfOrder,h₁,h₂,hword,inverseFirst,
    jetMatrixCoefficient_zero,hzero] using h

theorem physical_fourth_coordinate (hd : 0<d) (g : Field d N) {μ : ℝ} (hp : 0<μ)
    (s : ℝ) (z x : Site d N) (k : Fin 2) :
    let G := (angularOperator d N μ)⁻¹
    let Cj := fun n => angularInsertion μ (physicalInsertionCoefficient g μ s n)
    let E := fun j => jetCoefficient j (jetResponseEnds g μ s z x k)
    deriv (fun r => centeredAngularFourth (perturbField g z k r) μ s x) 0 =
      E 0*inverseThird G (Cj 1) (Cj 2) (Cj 3) x z + E 1*inverseSecond G (Cj 1) (Cj 2) x z +
        E 2*inverseFirst G (Cj 1) x z + E 3*G x z := by
  have h := physical_response_coordinate_coefficient hd g hp s z x k 3 (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := physical_inverse_insertions hd g hp s
  have hdet : ((physicalJetMassMatrix g μ s).map jetResidue).det≠0 := by
    rw [physicalJetMass_residue,angularOperator_eq]
    exact ((pinnedLaplacian_posDef hd).add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg μ))).det_pos.ne'
  have hzero := congrFun (congrFun (jet_inverse_residue _ hdet) x) z
  rw [physicalJetMass_residue] at hzero
  change jetResidue ((physicalJetMassMatrix g μ s)⁻¹ x z) = _ at hzero
  simpa [Finset.sum_range_succ,physicalResponseOfOrder,h₁,h₂,h₃,jetMatrixCoefficient_zero,hzero] using h

end
end RFHeisenberg
