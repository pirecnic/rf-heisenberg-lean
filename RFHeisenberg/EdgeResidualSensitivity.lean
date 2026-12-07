import RFHeisenberg.FaceBilinearSensitivity

/-! # The physical residual current after removal of its relative curl

The second determinant in the differentiated current survives with a factor
μ². Its kernel is BG on the site lattice by the relative Green identity.
-/
namespace RFHeisenberg
open Matrix MeasureTheory Real
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def edgeResidual (μ : ℝ) (g : Field d N) (e : PinnedEdgeSlot d N) :=
  μ^2*((edgeMassOperator d N μ)⁻¹ *ᵥ physicalPlanarCurrent g μ) e

theorem edgeResidual_physical {μ : ℝ} (hμ : 0<μ) (g : Field d N) (e : PinnedEdgeSlot d N) :
    secondBondCoefficient g μ e - ((relativeCurlMatrix d N)ᵀ *ᵥ currentFacePotential g μ) e =
      edgeResidual μ g e := congrFun (secondBondCoefficient_face_residual g hμ) e

def edgeResidualKernel (μ : ℝ) (e : PinnedEdgeSlot d N) (y z : Site d N) : ℝ :=
  let G := (angularOperator d N μ)⁻¹
  μ^2*∑ f, (edgeMassOperator d N μ)⁻¹ e f * planarCurrent (fun x => G x y) (fun x => G x z) f

theorem edgeResidual_bilinear (μ : ℝ) (g : Field d N) (e : PinnedEdgeSlot d N) :
    edgeResidual μ g e = cartesianBilinear (edgeResidualKernel μ e) g := by
  simp only [edgeResidual,Matrix.mulVec,dotProduct]
  simp_rw [physical_planar_bilinear,cartesianBilinear,edgeResidualKernel,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro f _
  ring

def wedgeSiteVariation (μ : ℝ) (z : Site d N) (k : Fin 2) (g : Field d N) (x : Site d N) :=
  wedgeSourceColumn μ z k 0 x * greenFieldComponent μ g 1 x -
    wedgeSourceColumn μ z k 1 x * greenFieldComponent μ g 0 x

theorem edgeResidual_derivative {μ : ℝ} (hμ : 0<μ) (e : PinnedEdgeSlot d N) (g : Field d N)
    (z : Site d N) (k : Fin 2) :
    let G := (angularOperator d N μ)⁻¹
    let G₁ := (edgeMassOperator d N μ)⁻¹
    let U := greenFieldComponent μ g 0
    let V := greenFieldComponent μ g 1
    let P := wedgeSourceColumn μ z k 0
    let Q := wedgeSourceColumn μ z k 1
    2*deriv (fun r => edgeResidual μ (perturbField g z k r) e) 0 =
      μ^2*((G₁ *ᵥ physicalWedgeVariation μ z k g) e -
        ((pinnedIncidence d N*G) *ᵥ wedgeSiteVariation μ z k g) e) := by
  let G := (angularOperator d N μ)⁻¹
  let G₁ := (edgeMassOperator d N μ)⁻¹
  let U := greenFieldComponent μ g 0
  let V := greenFieldComponent μ g 1
  let P := wedgeSourceColumn μ z k 0
  let Q := wedgeSourceColumn μ z k 1
  let w := planarCurrent P V + planarCurrent U Q
  have hd (f) : HasDerivAt (fun r => physicalPlanarCurrent (perturbField g z k r) μ f) (w f) 0 := by
    simp only [physicalPlanarCurrent,perturbField_response]
    exact planarCurrent_hasDerivAt U V P Q f
  have hs : HasDerivAt (fun r => edgeResidual μ (perturbField g z k r) e) (μ^2*(G₁*ᵥ w) e) 0 :=
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun f _ => (hd f).const_mul (G₁ e f))).const_mul _
  dsimp only
  rw [hs.deriv]
  have h := congrArg (fun a => (G₁ *ᵥ a) e) (planarCurrent_variation_split U V P Q)
  change (G₁*ᵥ ((2:ℝ) • w)) e =
    (G₁ *ᵥ (physicalWedgeVariation μ z k g-pinnedGradient (wedgeSiteVariation μ z k g))) e at h
  rw [Matrix.mulVec_smul,Matrix.mulVec_sub,← pinnedIncidence_mulVec,Matrix.mulVec_mulVec,
    edgeGreen_gradient hμ] at h
  change 2*(G₁*ᵥw) e = (G₁*ᵥphysicalWedgeVariation μ z k g) e -
    ((pinnedIncidence d N*G)*ᵥwedgeSiteVariation μ z k g) e at h
  change 2*(μ^2*(G₁*ᵥw) e) = μ^2*_
  rw [← h]; ring

theorem edgeResidual_square_from_derivatives (μ : ℝ) (e : PinnedEdgeSlot d N) :
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, (edgeResidual μ g e)^2 ∂ν) = (1/3)*∑ z, ∫ g,
      (deriv (fun r => edgeResidual μ (perturbField g z 0 r) e) 0)^2 ∂ν := by
  let A := edgeResidualKernel μ e
  dsimp only
  simp_rw [edgeResidual_bilinear]
  simp only [cartesian_bilinear_square,(cartesian_field_derivative _ _ _ _).deriv,ite_true,
    cartesian_linear_square,← Finset.mul_sum]
  ring

theorem edgeResidual_moment_from_square (μ : ℝ) (e : PinnedEdgeSlot d N) (v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, (edgeResidual μ g e)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^4*(∫ g, (edgeResidual μ g e)^2 ∂ν))^(v+1) := by
  dsimp only
  simp_rw [edgeResidual_bilinear,cartesian_bilinear_square]
  exact cartesian_bilinear_even_moment _ v

end
end RFHeisenberg
