import RFHeisenberg.CurrentAverage

/-! # Field-coordinate sensitivity of the pinned planar current (QD.5c) -/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

/-- Sum of both endpoint values with zero at either outside pin. -/
def pinnedEndpointSum (f : Site d N → ℝ) (e : PinnedEdgeSlot d N) : ℝ :=
  f e.1 + if e.2.2 then (nextSite e.1 e.2.1).elim 0 f else 0

/-- First determinant in (QD.5c), evaluated on an arbitrary perturbation
of both coordinate responses. -/
def wedgeEdgeVariation (U V P Q : Site d N → ℝ) (e : PinnedEdgeSlot d N) : ℝ :=
  pinnedGradient P e * pinnedEndpointSum V e - pinnedGradient Q e * pinnedEndpointSum U e

theorem planarCurrent_variation_split (U V P Q : Site d N → ℝ) :
    (2:ℝ) • (planarCurrent P V + planarCurrent U Q) =
      wedgeEdgeVariation U V P Q -
        pinnedGradient (fun x => P x * V x - Q x * U x) := by
  funext e
  rcases e with ⟨x,i,b⟩
  cases b <;> cases h : nextSite x i <;> by_cases hl : (x i).val = 0 <;>
    simp [planarCurrent,pinnedGradient,pinnedEndpointSum,wedgeEdgeVariation,h,hl] <;> ring

theorem planarCurrent_hasDerivAt (U V P Q : Site d N → ℝ) (e : PinnedEdgeSlot d N) :
    HasDerivAt (fun s : ℝ => planarCurrent (fun x => U x+s*P x) (fun x => V x+s*Q x) e)
      (planarCurrent P V e + planarCurrent U Q e) 0 := by
  rcases e with ⟨x,i,b⟩
  cases b <;> cases h : nextSite x i <;> simp [planarCurrent,h]
  all_goals first | exact hasDerivAt_const _ _ |
    convert (((((hasDerivAt_id (0:ℝ)).mul_const (P x)).const_add (U x)).mul
      (((hasDerivAt_id (0:ℝ)).mul_const (Q _)).const_add (V _))).sub
      ((((hasDerivAt_id (0:ℝ)).mul_const (Q x)).const_add (V x)).mul
        (((hasDerivAt_id (0:ℝ)).mul_const (P _)).const_add (U _)))).div_const 2 using 1 <;>
      simp [id_def] <;> ring

theorem faceGreen_gradient_zero {μ : ℝ} (hμ : 0 < μ) (f : Site d N → ℝ) :
    relativeCurlMatrix d N *ᵥ ((edgeMassOperator d N μ)⁻¹ *ᵥ pinnedGradient f) = 0 := by
  rw [← pinnedIncidence_mulVec, Matrix.mulVec_mulVec f (edgeMassOperator d N μ)⁻¹,
    edgeGreen_gradient hμ, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    relativeCurlMatrix_incidence, Matrix.zero_mulVec]

/-- The gradient determinant in (QD.5c) is annihilated on each actual
relative face, including those meeting the pinned boundary. -/
theorem planarCurrent_face_variation {μ : ℝ} (hμ : 0 < μ) (U V P Q : Site d N → ℝ) :
    let D := relativeCurlMatrix d N
    let G₁ := (edgeMassOperator d N μ)⁻¹
    D *ᵥ (G₁ *ᵥ ((2:ℝ) • (planarCurrent P V + planarCurrent U Q))) =
      D *ᵥ (G₁ *ᵥ wedgeEdgeVariation U V P Q) := by
  dsimp only
  rw [planarCurrent_variation_split, Matrix.mulVec_sub, Matrix.mulVec_sub,
    faceGreen_gradient_zero hμ, sub_zero]

/-- An additive variation of precisely the indicated site and component. -/
def perturbField (ξ : Field d N) (z : Site d N) (k : Fin 2) (s : ℝ) : Field d N :=
  fun y i => ξ y i + s * (if i=k then (if y=z then (1:ℝ) else 0) else 0)

theorem perturbField_response (G : Matrix (Site d N) (Site d N) ℝ) (ξ : Field d N)
    (z : Site d N) (k i : Fin 2) (s : ℝ) :
    G *ᵥ (fun y => perturbField ξ z k s y i) =
      fun x => (G *ᵥ (fun y => ξ y i)) x + s * (if i=k then G x z else 0) := by
  classical
  funext x
  simp only [perturbField,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  by_cases h : i = k
  · simp [h,mul_ite,mul_comm]
  · simp [h]

def physicalPlanarCurrent (ξ : Field d N) (μ : ℝ) :=
  let G := (angularOperator d N μ)⁻¹
  planarCurrent (G *ᵥ (fun y => ξ y 0)) (G *ᵥ (fun y => ξ y 1))

/-- The derivative in (QD.5c) is taken with respect to the original
random field coordinate, before forming the Green responses. -/
theorem physical_current_deriv (ξ : Field d N) (μ : ℝ) (z : Site d N) (k : Fin 2) :
    let G := (angularOperator d N μ)⁻¹
    let U := G *ᵥ (fun y => ξ y 0)
    let V := G *ᵥ (fun y => ξ y 1)
    let P := fun x => if (0 : Fin 2)=k then G x z else 0
    let Q := fun x => if (1 : Fin 2)=k then G x z else 0
    (fun e => deriv (fun s => physicalPlanarCurrent (perturbField ξ z k s) μ e) 0) =
      planarCurrent P V + planarCurrent U Q := by
  dsimp only
  funext e
  simp only [physicalPlanarCurrent,perturbField_response]
  exact (planarCurrent_hasDerivAt _ _ _ _ e).deriv

def currentFacePotential (ξ : Field d N) (μ : ℝ) :=
  relativeCurlMatrix d N *ᵥ ((edgeMassOperator d N μ)⁻¹ *ᵥ physicalPlanarCurrent ξ μ)

private theorem hasDerivAt_matrix_eval {α β : Type*} [Fintype β] (A : Matrix α β ℝ)
    (f : ℝ → β → ℝ) (v : β → ℝ) (hf : ∀ b, HasDerivAt (fun s => f s b) (v b) 0)
    (a : α) : HasDerivAt (fun s => (A *ᵥ f s) a) ((A *ᵥ v) a) 0 := by
  simpa only [Matrix.mulVec,dotProduct] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => (hf b).const_mul (A a b))

/-- The differentiated face potential is expressed using just the difference
of the point-source Green column, with the longitudinal gradient removed. -/
theorem physical_face_coordinate_derivative (ξ : Field d N) {μ : ℝ} (hμ : 0 < μ)
    (z : Site d N) (k : Fin 2) :
    let G := (angularOperator d N μ)⁻¹
    let U := G *ᵥ (fun y => ξ y 0)
    let V := G *ᵥ (fun y => ξ y 1)
    let P := fun x => if (0 : Fin 2)=k then G x z else 0
    let Q := fun x => if (1 : Fin 2)=k then G x z else 0
    let D := relativeCurlMatrix d N
    let G₁ := (edgeMassOperator d N μ)⁻¹
    ∀ F, 2 * deriv (fun s => currentFacePotential (perturbField ξ z k s) μ F) 0 =
      (D *ᵥ (G₁ *ᵥ wedgeEdgeVariation U V P Q)) F := by
  let G := (angularOperator d N μ)⁻¹
  let U := G *ᵥ fun y => ξ y 0
  let V := G *ᵥ fun y => ξ y 1
  let P := fun x => if (0:Fin 2)=k then G x z else 0
  let Q := fun x => if (1:Fin 2)=k then G x z else 0
  let D := relativeCurlMatrix d N
  let G₁ := (edgeMassOperator d N μ)⁻¹
  let f (s : ℝ) := physicalPlanarCurrent (perturbField ξ z k s) μ
  let v := planarCurrent P V + planarCurrent U Q
  have hf (e) : HasDerivAt (fun s => f s e) (v e) 0 := by
    simp only [f,physicalPlanarCurrent,perturbField_response]
    exact planarCurrent_hasDerivAt U V P Q e
  dsimp only
  intro F
  have hh := hasDerivAt_matrix_eval D (fun s => G₁ *ᵥ f s) (G₁ *ᵥ v)
    (hasDerivAt_matrix_eval G₁ f v hf) F
  change 2 * deriv (fun s => (D *ᵥ (G₁ *ᵥ f s)) F) 0 = _
  rw [hh.deriv]
  have h := congrFun (planarCurrent_face_variation hμ U V P Q) F
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul] at h
  exact h

end
end RFHeisenberg
