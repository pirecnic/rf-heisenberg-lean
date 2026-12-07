import RFHeisenberg.RelativeGreen

/-! # Divergence of the quadratic planar current in (QD.5a)

For an oriented bond from x to y its current is Z_x ∧ Z_y / 2.
Pairing with a test gradient proves the identity on internal bonds and
on each pinned face without extending the random field across the box.
-/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

def planarCurrent (U V : Site d N → ℝ) (e : PinnedEdgeSlot d N) : ℝ :=
  if e.2.2 then (U e.1*(nextSite e.1 e.2.1).elim 0 V -
    V e.1*(nextSite e.1 e.2.1).elim 0 U)/2 else 0

private theorem current_gradient_edge (U V φ : Site d N → ℝ) (e : PinnedEdgeSlot d N) :
    2*planarCurrent U V e*pinnedGradient φ e =
      pinnedGradient U e * pinnedGradient (fun y => V y * φ y) e -
      pinnedGradient V e * pinnedGradient (fun y => U y * φ y) e := by
  rcases e with ⟨z,i,b⟩
  cases b <;> cases h : nextSite z i <;> by_cases hl : (z i).val=0 <;>
    simp [planarCurrent,pinnedGradient,h,hl] <;> ring

private theorem laplacian_weak_pair (f φ : Site d N → ℝ) :
    ∑ e, pinnedGradient f e * pinnedGradient φ e =
      ((pinnedLaplacian d N) *ᵥ f) ⬝ᵥ φ := by
  rw [pinnedGradient_pairing,← Matrix.mulVec_transpose]
  simp [pinnedLaplacian,Matrix.transpose_mul]

theorem planarCurrent_divergence (U V : Site d N → ℝ) (x : Site d N) :
    ((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V) x =
      (((pinnedLaplacian d N) *ᵥ U) x * V x -
       ((pinnedLaplacian d N) *ᵥ V) x * U x)/2 := by
  classical
  let φ : Site d N → ℝ := Pi.single x 1
  have one (v : Site d N → ℝ) : φ ⬝ᵥ v = v x := by simp [φ,dotProduct,Pi.single_apply,ite_mul]
  have mulone (v w : Site d N → ℝ) : v ⬝ᵥ (fun y => w y*φ y) = v x * w x := by
    simp [φ,dotProduct, Pi.single_apply,mul_ite]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun e _ => current_gradient_edge U V φ e)
  rw [Finset.sum_sub_distrib,laplacian_weak_pair,laplacian_weak_pair,mulone,mulone] at hs
  have hp : ∑ e, 2 * planarCurrent U V e * pinnedGradient φ e =
      2 * ((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V) x := by
    simp_rw [mul_assoc (2:ℝ)]
    rw [← Finset.mul_sum,← one ((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V),
      Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,pinnedIncidence_mulVec,dotProduct_comm]
    rfl
  rw [hp] at hs
  linarith

/-- Inserting the actual Green solutions cancels the two mass contributions. -/
theorem response_current_divergence (ξ : Field d N) {μ : ℝ} (hμ : 0 < μ) (x : Site d N) :
    let G := (angularOperator d N μ)⁻¹
    let U := G *ᵥ (fun y => ξ y 0)
    let V := G *ᵥ (fun y => ξ y 1)
    ((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V) x = (ξ x 0 * V x - ξ x 1 * U x)/2 := by
  let G := (angularOperator d N μ)⁻¹
  let U := G *ᵥ (fun y => ξ y 0)
  let V := G *ᵥ (fun y => ξ y 1)
  have he (i : Fin 2) : ((pinnedLaplacian d N) *ᵥ (G *ᵥ fun y => ξ y i)) x +
      μ^2*(G *ᵥ fun y => ξ y i) x = ξ x i := by
    have hh := congrArg (fun A : Matrix _ _ ℝ => (A *ᵥ (fun y => ξ y i)) x) (angularOperator_inv_right (d:=d) (N:=N) hμ)
    change ((angularOperator d N μ * G) *ᵥ (fun y => ξ y i)) x =
      ((1 : Matrix (Site d N) (Site d N) ℝ) *ᵥ (fun y => ξ y i)) x at hh
    rw [← Matrix.mulVec_mulVec,angularOperator_eq,Matrix.add_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,Matrix.one_mulVec] at hh
    exact hh
  change ((pinnedIncidence d N)ᵀ *ᵥ planarCurrent U V) x = _
  rw [planarCurrent_divergence]
  have hU : ((pinnedLaplacian d N)*ᵥ U) x = ξ x 0-μ^2*U x := by linarith only [he 0]
  have hV : ((pinnedLaplacian d N)*ᵥ V) x = ξ x 1-μ^2*V x := by linarith only [he 1]
  rw [hU,hV]
  change (_ * V x - _ * U x)/2 = (ξ x 0 * V x - ξ x 1 * U x)/2
  ring

end
end RFHeisenberg
