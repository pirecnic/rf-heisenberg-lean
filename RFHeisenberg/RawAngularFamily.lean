import RFHeisenberg.TruncatedAngularEquation

/-! # Differentiable coefficients of the physical stationary polynomial

The uncentered fourth coefficient kills the full residual in the truncated
polynomial ring. Its field derivative agrees with that of the centered
coefficient, since the subtracted mean is independent of the sample.
-/

namespace RFHeisenberg
open Matrix Polynomial
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def uncenteredAngularFourth (ξ : Field d N) (μ s : ℝ) : Site d N → ℝ :=
  -((angularOperator d N μ)⁻¹ *ᵥ rawFourthTorque ξ μ s)

theorem centeredAngularFourth_split (ξ : Field d N) (μ s : ℝ) :
    centeredAngularFourth ξ μ s = uncenteredAngularFourth ξ μ s +
      (angularOperator d N μ)⁻¹ *ᵥ meanFourthTorque μ s := by
  rw [centeredAngularFourth, uncenteredAngularFourth, Matrix.mulVec_sub]
  abel

theorem uncenteredAngularFourth_equation (ξ : Field d N) {μ : ℝ} (hp : 0 < μ) (s : ℝ) :
    angularOperator d N μ *ᵥ uncenteredAngularFourth ξ μ s = -rawFourthTorque ξ μ s := by
  rw [uncenteredAngularFourth, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    angularOperator_inv_right hp, Matrix.one_mulVec]

theorem jet4_unshifted_equation (hd : 0 < d) (ξ : Field d N) {μ : ℝ} (hp : 0 < μ)
    (s : ℝ) (x : Site d N) :
    jet4 (fourthAngleTorqueJet ξ μ s (pinnedAngularJet ξ μ s) (uncenteredAngularFourth ξ μ s) x)=0 := by
  rw [← map_zero jet4]
  apply (jet4_ext ..).mpr
  intro k hk
  have hc := (jet4_ext ..).mp (show jet4
    (fourthAngleTorqueJet ξ μ s (pinnedAngularJet ξ μ s) (centeredAngularFourth ξ μ s) x) =
      jet4 (monomial 4 (meanFourthTorque μ s x)) by
    rw [jet4_source_equation hd ξ hp, ← C_mul_X_pow_eq_monomial,map_mul,map_pow,jet4_const,mul_comm]) k hk
  rw [fourthAngleTorqueJet_coeff _ _ _ _ _ _ (by omega)] at hc ⊢
  by_cases h : 4=k
  · subst k
    simp only [uncenteredAngularFourth_equation ξ hp,Pi.neg_apply,coeff_zero]
    change rawFourthTorque ξ μ s x + -rawFourthTorque ξ μ s x = 0
    exact add_neg_cancel _
  · simpa [h,coeff_monomial] using hc

private theorem diff_matrix_field {α β : Type*} [Fintype α] (A : Matrix β α ℝ)
    (f : ℝ → α → ℝ) (t : ℝ) (h : ∀ x, DifferentiableAt ℝ (fun r => f r x) t) (x : β) :
    DifferentiableAt ℝ (fun r => (A *ᵥ f r) x) t := by
  simp only [Matrix.mulVec,dotProduct]
  exact DifferentiableAt.fun_sum (fun y _ => (h y).const_mul _)

private theorem diff_gradient_field (f : ℝ → Site d N → ℝ) (t : ℝ)
    (h : ∀ x, DifferentiableAt ℝ (fun r => f r x) t) (e : PinnedEdgeSlot d N) :
    DifferentiableAt ℝ (fun r => pinnedGradient (f r) e) t := by
  simp only [← pinnedIncidence_mulVec]
  exact diff_matrix_field _ _ _ h _

/-- All four actual finite-volume coefficients along a differentiable
change of field and of background angle, including physical pin edges. -/
theorem physical_angular_family_differentiable (ξ : ℝ → Field d N) (s : ℝ → ℝ)
    (μ t : ℝ) (hξ : ∀ x k, DifferentiableAt ℝ (fun r => ξ r x k) t)
    (hs : DifferentiableAt ℝ s t) :
    let h := fun r => pinnedAngularJet (ξ r) μ (s r)
    (∀ x, DifferentiableAt ℝ (fun r => (h r).first x) t) ∧
    (∀ x, DifferentiableAt ℝ (fun r => (h r).second x) t) ∧
    (∀ x, DifferentiableAt ℝ (fun r => (h r).third x) t) ∧
    (∀ x, DifferentiableAt ℝ (fun r => uncenteredAngularFourth (ξ r) μ (s r) x) t) := by
  let j := fun r => pinnedAngularJet (ξ r) μ (s r)
  have hf (x) : DifferentiableAt ℝ (fun r => longitudinal (ξ r) (s r) x) t := by
    exact ((hξ x 0).mul hs.cos).add ((hξ x 1).mul hs.sin)
  have ha (x) : DifferentiableAt ℝ (fun r => transverse (ξ r) (s r) x) t := by
    exact ((hξ x 0).neg.mul hs.sin).add ((hξ x 1).mul hs.cos)
  have hu (x) : DifferentiableAt ℝ (fun r => (j r).first x) t := diff_matrix_field _ _ _ ha x
  have hv (x) : DifferentiableAt ℝ (fun r => (j r).second x) t :=
    diff_matrix_field _ _ _ (fun y => (hf y).neg.mul (hu y)) x
  have hb := diff_gradient_field (fun r => (j r).first) t hu
  have hbb := diff_gradient_field (fun r => (j r).second) t hv
  have hdiv (x) : DifferentiableAt ℝ (fun r => cubicDivergence (j r).first x) t :=
    diff_matrix_field _ _ _ (fun e => (hb e).pow 3) x
  have hw (x) : DifferentiableAt ℝ (fun r => (j r).third x) t :=
    diff_matrix_field _ _ _ (fun y => ((((hf y).neg.mul (hv y)).sub
      (((ha y).mul ((hu y).pow 2)).div_const 2)).add ((hdiv y).div_const 6)).add
        ((((hu y).pow 3).const_mul (μ^2)).div_const 6)) x
  refine ⟨hu,hv,hw,fun x => ?_⟩
  apply DifferentiableAt.neg
  apply diff_matrix_field
  intro y
  simp only [rawFourthTorque,torqueJet_fourth]
  have he : DifferentiableAt ℝ (fun r => ∑ e, pinnedIncidence d N e y *
      (-((pinnedGradient (j r).first e)^2*pinnedGradient (j r).second e/2))) t :=
    DifferentiableAt.fun_sum (fun e _ => ((((hb e).pow 2).mul (hbb e)).div_const 2).neg.const_mul _)
  have hm := ((((hu y).pow 2).const_mul (μ^2)).mul (hv y)).div_const 2
  have hpos := ((he.sub hm).add ((hf y).mul (hw y))).add (((ha y).mul (hu y)).mul (hv y))
  exact hpos.sub (((hf y).mul ((hu y).pow 3)).div_const 6)

def quarticAnglePolynomial (h : AngularJet d N) (q : Site d N → ℝ) (x : Site d N) : ℝ[X] :=
  jetPolynomial (h.first x) (h.second x) (h.third x) + monomial 4 (q x)

def physicalUncenteredPolynomial (ξ : Field d N) (μ s : ℝ) :=
  quarticAnglePolynomial (pinnedAngularJet ξ μ s) (uncenteredAngularFourth ξ μ s)

def physicalAngularDifferential (ξ : ℝ → Field d N) (s : ℝ → ℝ) (μ t : ℝ)
    (x : Site d N) : ℝ[X] :=
  let j := fun r => pinnedAngularJet (ξ r) μ (s r)
  jetPolynomial (deriv (fun r => (j r).first x) t)
    (deriv (fun r => (j r).second x) t) (deriv (fun r => (j r).third x) t) +
      monomial 4 (deriv (fun r => uncenteredAngularFourth (ξ r) μ (s r) x) t)

theorem physicalAngularDifferential_spec (ξ : ℝ → Field d N) (s : ℝ → ℝ) (μ t : ℝ)
    (hξ : ∀ x k, DifferentiableAt ℝ (fun r => ξ r x k) t) (hs : DifferentiableAt ℝ s t)
    (x : Site d N) :
    HasJetDerivAt (fun r => physicalUncenteredPolynomial (ξ r) μ (s r) x)
      (physicalAngularDifferential ξ s μ t x) t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := physical_angular_family_differentiable ξ s μ t hξ hs
  exact (((hasJetDerivAt_monomial (h₁ x).hasDerivAt 1).add
    (hasJetDerivAt_monomial (h₂ x).hasDerivAt 2)).add
    (hasJetDerivAt_monomial (h₃ x).hasDerivAt 3)).add (hasJetDerivAt_monomial (h₄ x).hasDerivAt 4)

end
end RFHeisenberg
