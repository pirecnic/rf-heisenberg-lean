import RFHeisenberg.RelativeCurl
import RFHeisenberg.NormalFormCoefficients

/-! # Pinned scalar and relative one-form resolvents (QD.4), (QD.5b) -/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def edgeMassOperator (d N : ℕ) (μ : ℝ) : Matrix (PinnedEdgeSlot d N) (PinnedEdgeSlot d N) ℝ :=
  let B := pinnedIncidence d N
  let D := relativeCurlMatrix d N
  B * Bᵀ + Dᵀ * D + μ^2 • 1

theorem edgeMass_posDef {μ : ℝ} (hμ : 0 < μ) : (edgeMassOperator d N μ).PosDef := by
  let B := pinnedIncidence d N
  let D := relativeCurlMatrix d N
  have h₁ : (B*Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B
  have h₂ : (Dᵀ*D).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self D
  have hm : (μ^2 • (1 : Matrix (PinnedEdgeSlot d N) (PinnedEdgeSlot d N) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hμ)
  change (B*Bᵀ + Dᵀ*D + μ^2 • 1).PosDef
  rw [add_comm]
  exact hm.add_posSemidef (h₁.add h₂)

theorem edgeMass_gradient (μ : ℝ) :
    edgeMassOperator d N μ * pinnedIncidence d N = pinnedIncidence d N * angularOperator d N μ := by
  simp only [edgeMassOperator,angularOperator_eq,pinnedLaplacian,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_assoc,relativeCurlMatrix_incidence, Matrix.mul_zero,add_zero,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

theorem edgeGreen_gradient {μ : ℝ} (hμ : 0 < μ) :
    (edgeMassOperator d N μ)⁻¹ * pinnedIncidence d N =
      pinnedIncidence d N * (angularOperator d N μ)⁻¹ := by
  let K := edgeMassOperator d N μ
  let A := angularOperator d N μ
  let B := pinnedIncidence d N
  have hK : K⁻¹*K=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (edgeMass_posDef hμ).det_pos.ne')
  have hA : A*A⁻¹=1 := angularOperator_inv_right hμ
  have h := congrArg (fun P : Matrix _ _ ℝ => K⁻¹*P*A⁻¹) (edgeMass_gradient (d:=d) (N:=N) μ)
  change K⁻¹*(K*B)*A⁻¹=K⁻¹*(B*A)*A⁻¹ at h
  rw [← Matrix.mul_assoc K⁻¹ K,hK,Matrix.one_mul,Matrix.mul_assoc K⁻¹,
    Matrix.mul_assoc B A,hA,Matrix.mul_one] at h
  exact h.symm

theorem edgeGreen_divergence {μ : ℝ} (hμ : 0 < μ) :
    (pinnedIncidence d N)ᵀ * (edgeMassOperator d N μ)⁻¹ =
      (angularOperator d N μ)⁻¹ * (pinnedIncidence d N)ᵀ := by
  have h := congrArg Matrix.transpose (edgeGreen_gradient (d:=d) (N:=N) hμ)
  have hK : (edgeMassOperator d N μ)ᵀ = edgeMassOperator d N μ := by
    simp [edgeMassOperator,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_smul]
  have hA : (angularOperator d N μ)ᵀ = angularOperator d N μ := by
    simp [angularOperator_eq,pinnedLaplacian,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_smul]
  simpa only [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,hK,hA] using h

/-- The exact projection identity, with the mass retained. This also holds
on the extra zero slots: the massive inverse there acts by inverse mass. -/
theorem edgeGreen_projection {μ : ℝ} (hμ : 0 < μ) :
    let D := relativeCurlMatrix d N
    let B := pinnedIncidence d N
    let G₁ := (edgeMassOperator d N μ)⁻¹
    let G := (angularOperator d N μ)⁻¹
    1-Dᵀ*D*G₁ = B*G*Bᵀ+μ^2 • G₁ := by
  dsimp only
  let K := edgeMassOperator d N μ
  have hK : K*K⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (edgeMass_posDef hμ).det_pos.ne')
  change (pinnedIncidence d N*(pinnedIncidence d N)ᵀ +
    (relativeCurlMatrix d N)ᵀ*relativeCurlMatrix d N + μ^2 • 1)*K⁻¹=1 at hK
  simp only [Matrix.add_mul, Matrix.smul_mul,Matrix.one_mul] at hK
  rw [Matrix.mul_assoc (pinnedIncidence d N),edgeGreen_divergence hμ,
    ← Matrix.mul_assoc (pinnedIncidence d N)] at hK
  change 1-(relativeCurlMatrix d N)ᵀ*relativeCurlMatrix d N*K⁻¹ =
    pinnedIncidence d N*(angularOperator d N μ)⁻¹*(pinnedIncidence d N)ᵀ+μ^2 • K⁻¹
  rw [← hK]
  abel

end
end RFHeisenberg
