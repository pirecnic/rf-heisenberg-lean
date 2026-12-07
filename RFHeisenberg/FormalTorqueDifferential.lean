import RFHeisenberg.RawAngularFamily

/-! # The linearized equation of the actual finite-order stationary solution

Both the external field path and the background angle may vary. The mass
and the physical pinned incidence matrix remain fixed.
-/

namespace RFHeisenberg
open Polynomial Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def polynomialLinear {α β : Type*} [Fintype α] (A : Matrix β α ℝ) (v : α → ℝ[X]) (x : β) :=
  ∑ y, C (A x y) * v y

theorem eval_polynomialLinear {α β : Type*} [Fintype α] (A : Matrix β α ℝ)
    (v : α → ℝ[X]) (x : β) (t : ℝ) :
    (polynomialLinear A v x).eval t = ∑ y, A x y * (v y).eval t := by
  simp only [polynomialLinear,eval_finset_sum,eval_mul,eval_C]

def torqueSin (p : ℝ[X]) := p - C (1/6:ℝ)*p^3
def torqueCos (p : ℝ[X]) := 1 - C (1/2:ℝ)*p^2

def polynomialTorque (μ : ℝ) (f a : Site d N → ℝ) (p : Site d N → ℝ[X]) (x : Site d N) :=
  polynomialLinear (pinnedIncidence d N)ᵀ (fun e =>
    torqueSin (polynomialLinear (pinnedIncidence d N) p e)) x + C (μ^2)*torqueSin (p x) -
      X*(C (a x)*torqueCos (p x)-C (f x)*torqueSin (p x))

theorem polynomialTorque_physical (ξ : Field d N) (μ s : ℝ) (h : AngularJet d N)
    (q : Site d N → ℝ) (x : Site d N) :
    polynomialTorque μ (longitudinal ξ s) (transverse ξ s) (quarticAnglePolynomial h q) x =
      fourthAngleTorqueJet ξ μ s h q x := by
  apply Polynomial.funext
  intro t
  have he (y) : (quarticAnglePolynomial h q y).eval t = quarticAngleAt t h q y := by
    simp [quarticAnglePolynomial,jetPolynomial,quarticAngleAt,quarticAngleValue,eval_monomial]
    <;> ring
  have hb (e) : (polynomialLinear (pinnedIncidence d N) (quarticAnglePolynomial h q) e).eval t =
      pinnedGradient (quarticAngleAt t h q) e := by
    simp only [polynomialLinear,eval_finset_sum,eval_mul,eval_C,he,← pinnedIncidence_mulVec]
    rfl
  rw [fourthAngleTorqueJet_eval]
  dsimp only
  unfold polynomialTorque
  simp only [torqueSin,torqueCos,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_one,eval_X,he]
  rw [eval_polynomialLinear]
  simp only [torqueSin,eval_sub,eval_mul,eval_pow,eval_C,hb,quartic_pinnedGradient,transpose_apply]
  simp only [quarticAngleAt,div_eq_mul_inv]
  congr 1 <;> ring

theorem HasJetDerivAt.left_const {P : ℝ → ℝ[X]} {p : ℝ[X]} {t : ℝ}
    (h : HasJetDerivAt P p t) (a : ℝ[X]) : HasJetDerivAt (fun r => a*P r) (a*p) t := by
  simpa using (hasJetDerivAt_const a t).mul h

theorem hasJetDerivAt_linear {α β : Type*} [Fintype α] (A : Matrix β α ℝ)
    (P : ℝ → α → ℝ[X]) (p : α → ℝ[X]) (t : ℝ) (h : ∀ y, HasJetDerivAt (fun r => P r y) (p y) t)
    (x : β) : HasJetDerivAt (fun r => polynomialLinear A (P r) x) (polynomialLinear A p x) t :=
  hasJetDerivAt_sum _ _ _ (fun y => (h y).left_const _)

theorem HasJetDerivAt.torqueSin {P : ℝ → ℝ[X]} {p : ℝ[X]} {t : ℝ}
    (h : HasJetDerivAt P p t) : HasJetDerivAt (fun r => RFHeisenberg.torqueSin (P r))
      (torqueCos (P t)*p) t := by
  apply (h.sub ((h.pow 3).left_const (C (1/6:ℝ)))).congr_value
  apply Polynomial.funext
  intro z
  simp [torqueCos] <;> ring

theorem HasJetDerivAt.torqueCos {P : ℝ → ℝ[X]} {p : ℝ[X]} {t : ℝ}
    (h : HasJetDerivAt P p t) : HasJetDerivAt (fun r => RFHeisenberg.torqueCos (P r))
      (-(P t)*p) t := by
  apply ((hasJetDerivAt_const 1 t).sub ((h.pow 2).left_const (C (1/2:ℝ)))).congr_value
  apply Polynomial.funext
  intro z
  simp <;> ring

def polynomialHessianApply (μ : ℝ) (f a : Site d N → ℝ) (p w : Site d N → ℝ[X]) (x : Site d N) :=
  polynomialLinear (pinnedIncidence d N)ᵀ (fun e =>
    torqueCos (polynomialLinear (pinnedIncidence d N) p e) * polynomialLinear (pinnedIncidence d N) w e) x +
  (C (μ^2)*torqueCos (p x)+X*(C (a x)*p x+C (f x)*torqueCos (p x)))*w x

theorem polynomialTorque_derivative (μ t : ℝ) (f a : ℝ → Site d N → ℝ)
    (df da : Site d N → ℝ) (P : ℝ → Site d N → ℝ[X]) (w : Site d N → ℝ[X])
    (hf : ∀ x, HasDerivAt (fun r => f r x) (df x) t) (ha : ∀ x, HasDerivAt (fun r => a r x) (da x) t)
    (hv : ∀ x, HasJetDerivAt (fun r => P r x) (w x) t) (x : Site d N) :
    HasJetDerivAt (fun r => polynomialTorque μ (f r) (a r) (P r) x)
      (polynomialHessianApply μ (f t) (a t) (P t) w x -
        X*(C (da x)*torqueCos (P t x)-C (df x)*torqueSin (P t x))) t := by
  have hg := hasJetDerivAt_linear (pinnedIncidence d N) _ _ t hv
  have he := hasJetDerivAt_linear (pinnedIncidence d N)ᵀ _ _ t (fun e => (hg e).torqueSin) x
  have hm := (hv x).torqueSin.left_const (C (μ^2))
  have h₁ := (hasJetDerivAt_C (ha x)).mul (hv x).torqueCos
  have h₂ := (hasJetDerivAt_C (hf x)).mul (hv x).torqueSin
  apply ((he.add hm).sub ((h₁.sub h₂).left_const X)).congr_value
  unfold polynomialHessianApply
  ring

/-- Linearized equation modulo degree five for the explicit polynomial in
the physical field. The derivative of every scalar coefficient is genuine. -/
theorem physical_jet_linear_equation (hd : 0 < d) {μ : ℝ} (hp : 0 < μ)
    (ξ : ℝ → Field d N) (s : ℝ → ℝ) (t : ℝ) (hξ : ∀ x k, DifferentiableAt ℝ (fun r => ξ r x k) t)
    (hs : DifferentiableAt ℝ s t) (df da : Site d N → ℝ)
    (hf : ∀ x, HasDerivAt (fun r => longitudinal (ξ r) (s r) x) (df x) t)
    (ha : ∀ x, HasDerivAt (fun r => transverse (ξ r) (s r) x) (da x) t) (x : Site d N) :
    let P := physicalUncenteredPolynomial (ξ t) μ (s t)
    jet4 (polynomialHessianApply μ (longitudinal (ξ t) (s t)) (transverse (ξ t) (s t)) P
      (physicalAngularDifferential ξ s μ t) x) =
        jet4 (X*(C (da x)*torqueCos (P x)-C (df x)*torqueSin (P x))) := by
  dsimp only
  rw [← sub_eq_zero, ← map_sub]
  have hl := polynomialTorque_derivative μ t _ _ _ _ _ _ hf ha
    (physicalAngularDifferential_spec ξ s μ t hξ hs) x
  rw [← map_zero jet4]
  apply jet4_differentiate _ _ _ _ t hl (hasJetDerivAt_const 0 t)
  intro r
  rw [physicalUncenteredPolynomial, polynomialTorque_physical, jet4_unshifted_equation hd _ hp, map_zero]

end
end RFHeisenberg
