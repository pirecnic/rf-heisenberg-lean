import RFHeisenberg.AngularHessian

/-! # Resolvent coefficients through cubic order in (M.6)–(M.8)

The mass is included as additional site rows in the gradient. The
coefficient identities involve finite matrix multiplication only.
-/

namespace RFHeisenberg
open Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

abbrev AngularMassSlot (d N : ℕ) := PinnedEdgeSlot d N ⊕ Site d N

def angularMassGradient (d N : ℕ) (μ : ℝ) : Matrix (AngularMassSlot d N) (Site d N) ℝ :=
  Sum.elim (pinnedIncidence d N) (μ • (1 : Matrix (Site d N) (Site d N) ℝ))

theorem angularMassGradient_form (α : PinnedEdgeSlot d N → ℝ) (c : Site d N → ℝ) (μ : ℝ) :
    let D := angularMassGradient d N μ
    Dᵀ * diagonal (Sum.elim α c) * D = pinnedAngularHessian α (fun x => μ^2*c x) := by
  classical
  ext x y
  simp only [pinnedAngularHessian, Matrix.add_apply,Matrix.mul_apply,
    Fintype.sum_sum_type,angularMassGradient,Matrix.transpose_apply,Sum.elim_inl,Sum.elim_inr,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.diagonal_apply]
  by_cases h : x=y
  · subst y
    simp [mul_ite,pow_two,mul_comm,mul_left_comm]
  · simp [h,Ne.symm h,mul_ite,ite_mul]

theorem angularMassGradient_gram (μ : ℝ) :
    (angularMassGradient d N μ)ᵀ * angularMassGradient d N μ = angularOperator d N μ := by
  have he := angularMassGradient_form (d:=d) (N:=N) (fun _ => 1) (fun _ => 1) μ
  have hdiag : diagonal (Sum.elim (fun _ : PinnedEdgeSlot d N => (1:ℝ)) (fun _ : Site d N => 1)) = 1 := by
    apply congrArg Matrix.diagonal (show Sum.elim (fun _ : PinnedEdgeSlot d N => (1:ℝ)) (fun _ : Site d N => 1) = fun _ => 1 by funext e; cases e <;> rfl)
  dsimp only at he
  rw [hdiag,Matrix.mul_one] at he
  rw [he,angularOperator_eq,pinnedAngularHessian,pinnedLaplacian]
  simp only [Matrix.diagonal_one,Matrix.mul_one,mul_one]
  congr 1
  ext x y
  by_cases h : x=y <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]

/-- The coefficient operator can be assembled from one scalar on each
physical edge and one on each mass row, as in the transformed Hessian. -/
def angularInsertion (μ : ℝ) (c : AngularMassSlot d N → ℝ) :=
  let D := angularMassGradient d N μ
  Dᵀ * diagonal c * D

theorem angularMassForm_insertion (α : PinnedEdgeSlot d N → ℝ) (u v : Site d N → ℝ) (μ : ℝ) :
    angularMassForm α u v μ = angularInsertion μ (Sum.elim (angularConductance α u)
      (fun x => u x*Real.cos (v x))) := by
  rw [angularInsertion,angularMassGradient_form,angularMassForm]
  simp only [mul_assoc]

section MatrixJet
variable {R : Type*} [Ring R]

/-- Solutions of the successive left inverse equations. The constant
coefficient G satisfies A*G=1 in the application. -/
def inverseFirst (G P : R) := -(G*P*G)
def inverseSecond (G P Q : R) := -(G*(P*inverseFirst G P+Q*G))
def inverseThird (G P Q S : R) := -(G*(P*inverseSecond G P Q+Q*inverseFirst G P+S*G))

theorem inverse_jet_equations (A G P Q S : R) (hAG : A*G=1) :
    A*inverseFirst G P + P*G = 0 ∧
    A*inverseSecond G P Q + P*inverseFirst G P + Q*G = 0 ∧
    A*inverseThird G P Q S + P*inverseSecond G P Q + Q*inverseFirst G P + S*G = 0 := by
  simp only [inverseThird,inverseSecond,inverseFirst,mul_neg,← mul_assoc,hAG,one_mul]
  constructor
  · abel
  constructor <;> abel

theorem inverse_jet_unique (A G P Q S U V W : R) (hGA : G*A=1)
    (hU : A*U+P*G=0) (hV : A*V+P*U+Q*G=0) (hW : A*W+P*V+Q*U+S*G=0) :
    U=inverseFirst G P ∧ V=inverseSecond G P Q ∧ W=inverseThird G P Q S := by
  have solve (u v : R) (h : A*u+v=0) : u = -(G*v) := by
    have hh := congrArg (fun a => G*a) (eq_neg_of_add_eq_zero_left h)
    simpa [← mul_assoc,hGA] using hh
  have hu := solve U _ hU
  have hv := solve V (P*U+Q*G) (by rw [← add_assoc,hV])
  have hw := solve W (P*V+Q*U+S*G) (by simpa only [add_assoc] using hW)
  simp only [inverseFirst,inverseSecond,inverseThird,hu,hv,hw,← mul_assoc]
  simp

theorem inverse_jet_words (G P Q S : R) :
    inverseSecond G P Q = G*P*G*P*G-G*Q*G ∧
    inverseThird G P Q S = -(G*P*G*P*G*P*G)+G*P*G*Q*G+G*Q*G*P*G-G*S*G := by
  unfold inverseThird inverseSecond inverseFirst
  constructor <;> noncomm_ring
end MatrixJet

/-- Inserting DᵀCᵢD in every word leaves the intermediate differentiated
Green kernels DGDᵀ and outside kernels GDᵀ, DG. -/
theorem three_insertions_factor (μ : ℝ) (G : Matrix (Site d N) (Site d N) ℝ)
    (c₁ c₂ c₃ : AngularMassSlot d N → ℝ) :
    let D := angularMassGradient d N μ
    let K := D*G*Dᵀ
    G*angularInsertion μ c₁*G*angularInsertion μ c₂*G*angularInsertion μ c₃*G =
      (G*Dᵀ)*diagonal c₁*K*diagonal c₂*K*diagonal c₃*(D*G) := by
  simp only [angularInsertion,Matrix.mul_assoc]

end
end RFHeisenberg
