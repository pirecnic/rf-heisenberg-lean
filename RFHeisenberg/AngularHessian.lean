import RFHeisenberg.PinnedGreen
import RFHeisenberg.NormalFormCoefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Ground-state transform for the angular Hessian with physical pins

The incidence matrix differentiates functions extended by zero. The
multiplier `u` in the transformed edge conductance extends by one.
The resulting boundary correction gives the finite-box forms of (M.5)
and the point-source Green identity (M.6).
-/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

/-- Weighted physical incidence form with an arbitrary real onsite potential. -/
def pinnedAngularHessian (α : PinnedEdgeSlot d N → ℝ) (c : Site d N → ℝ) :
    Matrix (Site d N) (Site d N) ℝ :=
  (pinnedIncidence d N)ᵀ * diagonal α * pinnedIncidence d N + diagonal c

/-- On an interior edge the weight gains the product of the two multipliers.
Both upper and lower pinned edges have exterior multiplier one. -/
def angularConductance (α : PinnedEdgeSlot d N → ℝ) (u : Site d N → ℝ)
    (e : PinnedEdgeSlot d N) : ℝ :=
  α e * u e.1 * (if e.2.2 then (nextSite e.1 e.2.1).elim 1 u else 1)

private def pinContribution (α : PinnedEdgeSlot d N → ℝ) (x : Site d N)
    (e : PinnedEdgeSlot d N) : ℝ :=
  if e.1 = x ∧ (if e.2.2 then nextSite e.1 e.2.1 = none else (e.1 e.2.1).val = 0)
    then α e else 0

/-- Sum of the weights of the physical pinned bonds incident to a site. -/
def angularPinWeight (α : PinnedEdgeSlot d N → ℝ) (x : Site d N) : ℝ :=
  ∑ e, pinContribution α x e

theorem angularPinWeight_eq (α : PinnedEdgeSlot d N → ℝ) (x : Site d N) :
    angularPinWeight α x = ∑ i, ((if nextSite x i = none then α (x,i,true) else 0) +
      (if (x i).val = 0 then α (x,i,false) else 0)) := by
  classical
  unfold angularPinWeight
  rw [Fintype.sum_prod_type,Finset.sum_eq_single x]
  · simp [Fintype.sum_prod_type, pinContribution]
  · intro z _ h
    simp [pinContribution,h]
  · simp

private theorem angularHessian_apply (α : PinnedEdgeSlot d N → ℝ) (c f : Site d N → ℝ)
    (x : Site d N) : (pinnedAngularHessian α c *ᵥ f) x =
      (∑ e, pinnedIncidence d N e x * (α e * pinnedGradient f e)) + c x*f x := by
  simp only [pinnedAngularHessian,Matrix.add_mulVec,← Matrix.mulVec_mulVec,
    pinnedIncidence_mulVec,Pi.add_apply,Matrix.mulVec_diagonal]
  change (∑ e, _ * (diagonal α *ᵥ pinnedGradient f) e) + _ = _
  simp only [Matrix.mulVec_diagonal, Matrix.transpose_apply]

private theorem ground_edge (α : PinnedEdgeSlot d N → ℝ) (u f : Site d N → ℝ)
    (x : Site d N) (e : PinnedEdgeSlot d N) :
    u x * (pinnedIncidence d N e x * (α e * pinnedGradient (u*f) e)) =
      pinnedIncidence d N e x * (angularConductance α u e * pinnedGradient f e) +
        (u x*f x) * (pinnedIncidence d N e x * (α e * pinnedGradient u e) -
          pinContribution α x e) := by
  change u x * (pinnedGradient (fun z => if z = x then 1 else 0) e * _) =
    pinnedGradient (fun z => if z = x then 1 else 0) e * _ + _ *
      (pinnedGradient (fun z => if z = x then 1 else 0) e * _ - _)
  obtain ⟨z,i,b⟩ := e
  cases b <;> cases hn : nextSite z i with
  | none =>
    by_cases hx : z = x <;> by_cases h₀ : (z i).val = 0 <;>
      simp_all [pinnedGradient,angularConductance,pinContribution] <;> ring
  | some y =>
    by_cases hx : z = x <;> by_cases hy : y = x <;> by_cases h₀ : (z i).val = 0 <;>
      simp_all [pinnedGradient,angularConductance,pinContribution] <;> ring

/-- The matrix identity before using the ground-state equation. The term
subtracted from the diagonal is the explicit sum of the pinned weights. -/
theorem pinnedAngularHessian_ground_transform (α : PinnedEdgeSlot d N → ℝ)
    (c u : Site d N → ℝ) :
    diagonal u * pinnedAngularHessian α c * diagonal u =
      pinnedAngularHessian (angularConductance α u) (fun x =>
        u x * ((pinnedAngularHessian α c *ᵥ u) x - angularPinWeight α x)) := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro y
  let f : Site d N → ℝ := Pi.single y 1
  change (_ *ᵥ f) = (_ *ᵥ f)
  funext x
  have hmul : diagonal u *ᵥ f = u*f := funext (Matrix.mulVec_diagonal u f)
  simp only [← Matrix.mulVec_mulVec,hmul,Matrix.mulVec_diagonal,angularHessian_apply,Pi.mul_apply]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => ground_edge α u f x e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_sub_distrib] at he
  unfold angularPinWeight
  linear_combination he

/-- The grounded equation cancels exactly the exterior pinning residual.
The remaining onsite potential is the physical mass term of (M.5). -/
theorem pinnedAngularHessian_ground_mass (α : PinnedEdgeSlot d N → ℝ)
    (c u v : Site d N → ℝ) (μ : ℝ)
    (hu : ∀ x, (pinnedAngularHessian α c *ᵥ u) x = μ^2 * Real.cos (v x) + angularPinWeight α x) :
    diagonal u * pinnedAngularHessian α c * diagonal u =
      pinnedAngularHessian (angularConductance α u) (fun x => μ^2 * u x * Real.cos (v x)) := by
  rw [pinnedAngularHessian_ground_transform]
  congr 1
  funext x
  rw [hu]
  ring

/-- The transformed operator on the right of (M.5). -/
def angularMassForm (α : PinnedEdgeSlot d N → ℝ) (u v : Site d N → ℝ) (μ : ℝ) :=
  pinnedAngularHessian (angularConductance α u) (fun x => μ^2 * u x * Real.cos (v x))

/-- Point-source Green representation (M.6). When `w` solves the linearized
field equation, its value at any site is the transformed Green entry times
the two ground-state factors and the source amplitude. -/
theorem pinnedAngularHessian_point_source (α : PinnedEdgeSlot d N → ℝ)
    (c u v w : Site d N → ℝ) (μ b : ℝ) (y x : Site d N)
    (hu : ∀ t, (pinnedAngularHessian α c *ᵥ u) t = μ^2 * Real.cos (v t) + angularPinWeight α t)
    (hdet : IsUnit (angularMassForm α u v μ).det)
    (hw : pinnedAngularHessian α c *ᵥ w = Pi.single y b) :
    w x = b * u x * u y * (angularMassForm α u v μ)⁻¹ x y := by
  let D := diagonal u
  let L := pinnedAngularHessian α c
  let K := angularMassForm α u v μ
  have hK : D*L*D = K := pinnedAngularHessian_ground_mass α c u v μ hu
  have hdet' : IsUnit ((D*L*D).det) := hK.symm ▸ hdet
  rw [Matrix.det_mul] at hdet'
  have hD : IsUnit D.det := isUnit_of_mul_isUnit_right hdet'
  have hcancel : D*K⁻¹*D*L = 1 := by
    have he : (D*K⁻¹*D*L)*D = D := by
      calc
        _ = D*(K⁻¹*(D*L*D)) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hK, Matrix.nonsing_inv_mul K hdet,Matrix.mul_one]
    calc
      D*K⁻¹*D*L = (D*K⁻¹*D*L)*D*D⁻¹ := (Matrix.mul_nonsing_inv_cancel_right D _ hD).symm
      _ = 1 := by rw [he, Matrix.mul_nonsing_inv D hD]
  have hh : w = (D*K⁻¹*D) *ᵥ Pi.single y b := by
    rw [← hw,Matrix.mulVec_mulVec,hcancel,Matrix.one_mulVec]
  have hx := congrFun hh x
  rw [Matrix.mulVec_single] at hx
  change w x = (D*K⁻¹*D) x y * b at hx
  simpa only [D, Matrix.mul_diagonal,Matrix.diagonal_mul, mul_comm,mul_left_comm,mul_assoc] using hx

/-- Nonlinear stationary equation (M.1) on the physical pinned box. -/
def angularStationarity (ξ : Field d N) (μ z s : ℝ) (v : Site d N → ℝ) (x : Site d N) : ℝ :=
  (∑ e, pinnedIncidence d N e x * Real.sin (pinnedGradient v e)) + μ^2 * Real.sin (v x) -
    z * transverse ξ (s + v x) x

/-- Internal edge weights and onsite potential of the linearization of (M.1). -/
def angularCosWeight (v : Site d N → ℝ) (e : PinnedEdgeSlot d N) : ℝ :=
  Real.cos (pinnedGradient v e)

def angularOnsite (ξ : Field d N) (μ z s : ℝ) (v : Site d N → ℝ) (x : Site d N) : ℝ :=
  μ^2 * Real.cos (v x) + z * longitudinal ξ (s + v x) x

/-- Differentiate the physical equation along any differentiable field and
angle path. The part from varying the interior angles is the pinned Hessian. -/
theorem angularStationarity_derivative (ξ : ℝ → Field d N) (v : ℝ → Site d N → ℝ)
    (s : ℝ → ℝ) (η : Field d N) (w : Site d N → ℝ) (σ μ z t : ℝ)
    (hξ : ∀ x k, HasDerivAt (fun r => ξ r x k) (η x k) t)
    (hv : ∀ x, HasDerivAt (fun r => v r x) (w x) t) (hs : HasDerivAt s σ t)
    (x : Site d N) :
    HasDerivAt (fun r => angularStationarity (ξ r) μ z (s r) (v r) x)
      ((pinnedAngularHessian (angularCosWeight (v t)) (angularOnsite (ξ t) μ z (s t) (v t))
        *ᵥ w) x + z * longitudinal (ξ t) (s t + v t x) x * σ -
          z * transverse η (s t + v t x) x) t := by
  have hgrad (e : PinnedEdgeSlot d N) :
      HasDerivAt (fun r => pinnedGradient (v r) e) (pinnedGradient w e) t := by
    simp only [← pinnedIncidence_mulVec, Matrix.mulVec,dotProduct]
    exact HasDerivAt.fun_sum (fun y _ => (hv y).const_mul _)
  have hedge :
      HasDerivAt (fun r => ∑ e, pinnedIncidence d N e x * Real.sin (pinnedGradient (v r) e))
        (∑ e, pinnedIncidence d N e x * (angularCosWeight (v t) e * pinnedGradient w e)) t :=
    HasDerivAt.fun_sum (fun e _ => (hgrad e).sin.const_mul _)
  have hθ := hs.add (hv x)
  have hq := (((hξ x 0).neg.mul hθ.sin).add ((hξ x 1).mul hθ.cos)).const_mul z
  convert (hedge.add ((hv x).sin.const_mul (μ^2))).sub hq using 1
  simp only [angularHessian_apply,angularOnsite,longitudinal,transverse,Pi.add_apply,Pi.neg_apply]
  ring

/-- Varying just one scalar field coordinate in a stationary family gives
the point-source equation used in (M.6). Stationarity is needed locally. -/
theorem angularStationarity_coordinate_source (ξ : ℝ → Field d N) (v : ℝ → Site d N → ℝ)
    (w : Site d N → ℝ) (s μ z t : ℝ) (y : Site d N) (k : Fin 2)
    (hξ : ∀ x l, HasDerivAt (fun r => ξ r x l) ((Pi.single y (Pi.single k 1) : Field d N) x l) t)
    (hv : ∀ x, HasDerivAt (fun r => v r x) (w x) t)
    (hstat : ∀ x, (fun r => angularStationarity (ξ r) μ z s (v r) x) =ᶠ[nhds t] fun _ => 0) :
    pinnedAngularHessian (angularCosWeight (v t)) (angularOnsite (ξ t) μ z s (v t)) *ᵥ w =
      Pi.single y (z * (if k = 0 then -Real.sin (s + v t y) else Real.cos (s + v t y))) := by
  funext x
  have h := angularStationarity_derivative ξ v (fun _ => s) _ w 0 μ z t hξ hv
    (hasDerivAt_const t s) x
  have hzero := h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (hstat x))
  simp only [mul_zero,add_zero,sub_eq_zero] at hzero
  rw [hzero]
  by_cases hxy : x = y <;> fin_cases k <;> simp [Pi.single_apply,transverse,hxy]

private theorem pinnedAngularHessian_one (α : PinnedEdgeSlot d N → ℝ) (c : Site d N → ℝ)
    (x : Site d N) : (pinnedAngularHessian α c *ᵥ 1) x = angularPinWeight α x + c x := by
  rw [angularHessian_apply]
  simp only [Pi.one_apply,mul_one,angularPinWeight]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change pinnedGradient (fun z => if z = x then 1 else 0) e *
      (α e * pinnedGradient (1 : Site d N → ℝ) e) = _
  obtain ⟨y,i,b⟩ := e
  cases b with
  | false =>
    by_cases h₀ : (y i).val = 0 <;> simp [pinnedGradient,pinContribution,h₀,ite_mul]
  | true =>
    cases hn : nextSite y i <;> simp [pinnedGradient,pinContribution,hn,ite_mul]

/-- The derivative of a stationary angular family gives the pinned
ground-state equation for `u = 1 + ∂ₛv`. -/
theorem angularStationarity_angle_ground (ξ : Field d N) (v : ℝ → Site d N → ℝ)
    (w : Site d N → ℝ) (μ z s : ℝ) (hv : ∀ x, HasDerivAt (fun r => v r x) (w x) s)
    (hstat : ∀ x, (fun r => angularStationarity ξ μ z r (v r) x) =ᶠ[nhds s] fun _ => 0)
    (x : Site d N) :
    (pinnedAngularHessian (angularCosWeight (v s)) (angularOnsite ξ μ z s (v s)) *ᵥ (1+w)) x =
      μ^2 * Real.cos (v s x) + angularPinWeight (angularCosWeight (v s)) x := by
  have h := angularStationarity_derivative (fun _ => ξ) v id 0 w 1 μ z s
    (fun y k => hasDerivAt_const s (ξ y k)) hv (hasDerivAt_id s) x
  have hz := h.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq (hstat x))
  simp only [id_eq,transverse,Pi.zero_apply,neg_zero,zero_mul,add_zero,mul_zero,sub_zero,mul_one] at hz
  rw [Matrix.mulVec_add,Pi.add_apply,pinnedAngularHessian_one,angularOnsite]
  linarith only [hz]

/-- Formula (M.6) for a locally stationary differentiable field path varying
one physical coordinate. The mass-form inverse is taken in the finite box. -/
theorem angularStationarity_coordinate_green (ξ : ℝ → Field d N) (v : ℝ → Site d N → ℝ)
    (u w : Site d N → ℝ) (s μ z t : ℝ) (y : Site d N) (k : Fin 2)
    (hξ : ∀ x l, HasDerivAt (fun r => ξ r x l) ((Pi.single y (Pi.single k 1) : Field d N) x l) t)
    (hv : ∀ x, HasDerivAt (fun r => v r x) (w x) t)
    (hstat : ∀ x, (fun r => angularStationarity (ξ r) μ z s (v r) x) =ᶠ[nhds t] fun _ => 0)
    (hu : ∀ x, (pinnedAngularHessian (angularCosWeight (v t)) (angularOnsite (ξ t) μ z s (v t))
        *ᵥ u) x = μ^2 * Real.cos (v t x) + angularPinWeight (angularCosWeight (v t)) x)
    (hdet : IsUnit (angularMassForm (angularCosWeight (v t)) u (v t) μ).det) (x : Site d N) :
    w x = z * (if k = 0 then -Real.sin (s + v t y) else Real.cos (s + v t y)) * u x * u y *
      (angularMassForm (angularCosWeight (v t)) u (v t) μ)⁻¹ x y :=
  pinnedAngularHessian_point_source _ _ _ _ _ _ _ _ _ hu hdet
    (angularStationarity_coordinate_source ξ v w s μ z t y k hξ hv hstat)

end
end RFHeisenberg
