import RFHeisenberg.PinnedNeighbors
import RFHeisenberg.EnergyUnits

/-! # Coefficient equations of the pinned angular change of variables (M.2)

Coefficient extraction is performed before substitution of the physical
disorder strength. The third-order cubic gradient is cubed edge by edge,
then multiplied by the transpose of the physical incidence matrix.
-/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

structure AngularJet (d N : ℕ) where
  first : Site d N → ℝ
  second : Site d N → ℝ
  third : Site d N → ℝ

def longitudinal (ξ : Field d N) (s : ℝ) (x : Site d N) : ℝ :=
  ξ x 0 * Real.cos s + ξ x 1 * Real.sin s

def transverse (ξ : Field d N) (s : ℝ) (x : Site d N) : ℝ :=
  -(ξ x 0) * Real.sin s + ξ x 1 * Real.cos s

def angularOperator (d N : ℕ) (μ : ℝ) : Matrix (Site d N) (Site d N) ℝ :=
  pinnedMassive d N (2*d+μ^2)

theorem angularOperator_eq (μ : ℝ) :
    angularOperator d N μ = pinnedLaplacian d N + μ^2 • 1 := by
  rw [angularOperator,pinnedMassive_eq,add_sub_cancel_left]

theorem angularOperator_inv_right {μ : ℝ} (hμ : 0 < μ) :
    angularOperator d N μ * (angularOperator d N μ)⁻¹ = 1 := by
  apply mul_eq_one_comm.mp
  unfold angularOperator
  have h : 2*(d:ℝ)<2*d+μ^2 := by linarith only [sq_pos_of_pos hμ]
  rw [pinnedMassive_inv_neumann h]
  exact pinnedNeumann_mul_massive h

def cubicDivergence (u : Site d N → ℝ) :=
  (pinnedIncidence d N)ᵀ *ᵥ fun e => (pinnedGradient u e)^3

def secondAngularSource (f u : Site d N → ℝ) (x : Site d N) : ℝ := -f x * u x

def thirdAngularSource (μ : ℝ) (f a u v : Site d N → ℝ) (x : Site d N) : ℝ :=
  -f x * v x - a x * (u x)^2/2 + cubicDivergence u x/6 + μ^2*(u x)^3/6

def pinnedAngularJet (ξ : Field d N) (μ s : ℝ) : AngularJet d N :=
  let G := (angularOperator d N μ)⁻¹
  let f := longitudinal ξ s
  let a := transverse ξ s
  let u := G *ᵥ a
  let v := G *ᵥ secondAngularSource f u
  ⟨u,v,G *ᵥ thirdAngularSource μ f a u v⟩

def SolvesAngularCoefficients (ξ : Field d N) (μ s : ℝ) (h : AngularJet d N) : Prop :=
  let A := angularOperator d N μ
  let f := longitudinal ξ s
  let a := transverse ξ s
  A *ᵥ h.first = a ∧ A *ᵥ h.second = secondAngularSource f h.first ∧
    A *ᵥ h.third = thirdAngularSource μ f a h.first h.second

/-- The three equations have a unique solution in the physical finite box. -/
theorem pinnedAngularJet_unique (ξ : Field d N) {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    ∀ h : AngularJet d N, SolvesAngularCoefficients ξ μ s h ↔ h = pinnedAngularJet ξ μ s := by
  let A := angularOperator d N μ
  have hright : A * A⁻¹ = 1 := angularOperator_inv_right hμ
  have hleft : A⁻¹ * A = 1 := mul_eq_one_comm.mp hright
  have solve (u w : Site d N → ℝ) (he : A *ᵥ u = w) : u = A⁻¹ *ᵥ w := by
    rw [← he, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  have can (w : Site d N → ℝ) : A *ᵥ (A⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec,hright,Matrix.one_mulVec]
  intro h
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    cases h with
    | mk u v w =>
      have e₁ := solve u _ h₁
      have e₂ := solve v _ h₂
      have e₃ := solve w _ h₃
      change v = A⁻¹ *ᵥ secondAngularSource (longitudinal ξ s) u at e₂
      change w = A⁻¹ *ᵥ thirdAngularSource μ (longitudinal ξ s) (transverse ξ s) u v at e₃
      subst u
      subst v
      subst w
      rfl
  · rintro rfl
    exact ⟨can _,can _,can _⟩

/-- The first response is exactly the transverse projection of the two
componentwise convolutions with the same pinned massive Green kernel. -/
theorem firstAngular_response (ξ : Field d N) (μ s : ℝ) (x : Site d N) :
    (pinnedAngularJet ξ μ s).first x =
      -(((angularOperator d N μ)⁻¹ *ᵥ fun y => ξ y 0) x)*Real.sin s +
        (((angularOperator d N μ)⁻¹ *ᵥ fun y => ξ y 1) x)*Real.cos s := by
  simp only [pinnedAngularJet, Matrix.mulVec, dotProduct, transverse, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end
end RFHeisenberg
