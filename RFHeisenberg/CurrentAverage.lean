import RFHeisenberg.BondCurrent
import RFHeisenberg.EndpointPrimitives
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Circular average of the second-order angular response in (QD.5a) -/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

theorem angular_cross_mean (a b c d : ℝ) :
    endpointMean (fun s => (a*Real.cos s+b*Real.sin s)*(-c*Real.sin s+d*Real.cos s)) =
      (a*d-b*c)/2 := by
  have h (s : ℝ) : (a*Real.cos s+b*Real.sin s)*(-c*Real.sin s+d*Real.cos s) =
      (a*d)*Real.cos s^2 + (-b*c)*Real.sin s^2 +
        (b*d-a*c)*(Real.sin s * Real.cos s) := by ring
  unfold endpointMean
  simp_rw [h]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun s : ℝ =>
    a*d*Real.cos s^2+-b*c*Real.sin s^2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s : ℝ => (b*d-a*c)*(Real.sin s*Real.cos s))).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous (fun s : ℝ => a*d*Real.cos s^2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s : ℝ => -b*c*Real.sin s^2)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_sin_sq,
    integral_cos_sq,integral_sin_mul_cos₁,endpointPeriod,
    Real.sin_two_pi,Real.sin_zero,Real.cos_zero,Real.cos_two_pi]
  field_simp [Real.pi_ne_zero]
  ring

theorem endpointMean_neg (f : ℝ → ℝ) : endpointMean (fun s => -(f s)) = -endpointMean f := by
  simp [endpointMean,neg_div]

theorem endpointMean_matrix {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (f : ℝ → β → ℝ)
    (hf : ∀ y, Continuous (fun s => f s y)) (x : α) :
    endpointMean (fun s => (M *ᵥ f s) x) = (M *ᵥ fun y => endpointMean (fun s => f s y)) x := by
  simp only [Matrix.mulVec,dotProduct,endpointMean]
  rw [intervalIntegral.integral_finset_sum (fun y _ => (continuous_const.mul (hf y)).intervalIntegrable _ _),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem second_response_mean (ξ : Field d N) {μ : ℝ} (hμ : 0 < μ) (x : Site d N) :
    let G := (angularOperator d N μ)⁻¹
    let U := G *ᵥ (fun y => ξ y 0)
    let V := G *ᵥ (fun y => ξ y 1)
    endpointMean (fun s => (pinnedAngularJet ξ μ s).second x) =
      -(G *ᵥ ((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V)) x := by
  let G := (angularOperator d N μ)⁻¹
  let U := G *ᵥ (fun y => ξ y 0)
  let V := G *ᵥ (fun y => ξ y 1)
  let f (s : ℝ) (y : Site d N) := -(longitudinal ξ s y)*(pinnedAngularJet ξ μ s).first y
  have hcont (y) : Continuous (fun s => f s y) := by
    simp only [f,firstAngular_response,longitudinal]
    fun_prop
  have hm (y) : endpointMean (fun s => f s y) = -((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V) y := by
    have hdiv := response_current_divergence ξ hμ y
    change ((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V) y = (ξ y 0*V y-ξ y 1*U y)/2 at hdiv
    rw [hdiv]
    have hf : (fun s => f s y) = (fun s => -((ξ y 0*Real.cos s+ξ y 1*Real.sin s)*
        (-(U y)*Real.sin s+V y*Real.cos s))) := by
      funext s
      simp only [f,longitudinal,firstAngular_response,neg_mul,U,V,G]
    rw [hf,endpointMean_neg,angular_cross_mean]
  change endpointMean (fun s => (G *ᵥ f s) x) = -(G *ᵥ ((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V)) x
  rw [endpointMean_matrix G f hcont x]
  simp_rw [hm]
  exact congrFun (Matrix.mulVec_neg _ G) x

/-- The derivative times the first bond difference in (QD.5a). For a
negative-side pin the current is zero and the angle average vanishes. -/
theorem first_bond_cross_mean (U V : Site d N → ℝ) (e : PinnedEdgeSlot d N) :
    endpointMean (fun s => (-(U e.1)*Real.cos s-V e.1*Real.sin s)*
      pinnedGradient (fun y => -(U y)*Real.sin s+V y*Real.cos s) e) = planarCurrent U V e := by
  let z := e.1
  have hgrad (s) : pinnedGradient (fun y => -(U y)*Real.sin s+V y*Real.cos s) e =
      -(pinnedGradient U e)*Real.sin s+pinnedGradient V e*Real.cos s := by
    rcases e with ⟨x,i,b⟩
    cases b <;> cases hn : nextSite x i <;> by_cases hl : (x i).val=0 <;>
      simp [pinnedGradient,hl,hn] <;> ring
  simp_rw [hgrad,sub_eq_add_neg,← neg_mul]
  rw [angular_cross_mean]
  rcases e with ⟨x,i,b⟩
  cases b <;> cases hn : nextSite x i <;> by_cases hl : (x i).val=0 <;>
    simp [pinnedGradient,hl,hn,planarCurrent] <;> ring

def secondBondCoefficient (ξ : Field d N) (μ : ℝ) (e : PinnedEdgeSlot d N) : ℝ :=
  pinnedGradient (fun x => endpointMean (fun s => (pinnedAngularJet ξ μ s).second x)) e +
  endpointMean (fun s => deriv (fun r => (pinnedAngularJet ξ μ r).first e.1) s *
    pinnedGradient (pinnedAngularJet ξ μ s).first e)

theorem secondBondCoefficient_projected (ξ : Field d N) {μ : ℝ} (hμ : 0 < μ) :
    let G := (angularOperator d N μ)⁻¹
    let B := pinnedIncidence d N
    let j := planarCurrent (G *ᵥ (fun y => ξ y 0)) (G *ᵥ (fun y => ξ y 1))
    secondBondCoefficient ξ μ = (1-B*G*Bᵀ) *ᵥ j := by
  let G := (angularOperator d N μ)⁻¹
  let U := G *ᵥ (fun y => ξ y 0)
  let V := G *ᵥ (fun y => ξ y 1)
  let j := planarCurrent U V
  let B := pinnedIncidence d N
  have hu (s) : (pinnedAngularJet ξ μ s).first = fun y => -(U y)*Real.sin s+V y*Real.cos s := by
    funext y; exact firstAngular_response ξ μ s y
  have hder (s y) : deriv (fun r => (pinnedAngularJet ξ μ r).first y) s =
      -(U y)*Real.cos s-V y*Real.sin s := by
    simp_rw [hu]
    apply ((((Real.hasDerivAt_sin s).const_mul (-(U y))).add
      ((Real.hasDerivAt_cos s).const_mul (V y))).deriv).trans
    ring
  have havg (y) : endpointMean (fun s => (pinnedAngularJet ξ μ s).second y) =
      -(G *ᵥ (Bᵀ *ᵥ j)) y := second_response_mean ξ hμ y
  change secondBondCoefficient ξ μ = (1-B*G*Bᵀ) *ᵥ j
  funext e
  simp only [secondBondCoefficient,havg,hder]
  simp only [hu,first_bond_cross_mean,Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply]
  change pinnedGradient (-(G *ᵥ (Bᵀ *ᵥ j))) e+j e = j e-(B *ᵥ (G *ᵥ (Bᵀ *ᵥ j))) e
  rw [← pinnedIncidence_mulVec,Matrix.mulVec_neg]
  simp [B,sub_eq_add_neg,add_comm]

theorem secondBondCoefficient_face_residual (ξ : Field d N) {μ : ℝ} (hμ : 0 < μ) :
    let G := (angularOperator d N μ)⁻¹
    let D := relativeCurlMatrix d N
    let G₁ := (edgeMassOperator d N μ)⁻¹
    let j := planarCurrent (G *ᵥ (fun y => ξ y 0)) (G *ᵥ (fun y => ξ y 1))
    secondBondCoefficient ξ μ - Dᵀ *ᵥ (D *ᵥ (G₁ *ᵥ j)) = μ^2 • (G₁ *ᵥ j) := by
  let G := (angularOperator d N μ)⁻¹
  let B := pinnedIncidence d N
  let D := relativeCurlMatrix d N
  let G₁ := (edgeMassOperator d N μ)⁻¹
  let j := planarCurrent (G *ᵥ (fun y => ξ y 0)) (G *ᵥ (fun y => ξ y 1))
  have he := edgeGreen_projection (d:=d) (N:=N) hμ
  change 1-Dᵀ*D*G₁ = B*G*Bᵀ+μ^2 • G₁ at he
  have hh : 1-B*G*Bᵀ-Dᵀ*D*G₁ = μ^2 • G₁ := by
    rw [sub_right_comm,he]
    abel
  have hs := congrArg (fun M : Matrix _ _ ℝ => M *ᵥ j) hh
  rw [secondBondCoefficient_projected ξ hμ]
  simpa only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Matrix.smul_mulVec] using hs

end
end RFHeisenberg
