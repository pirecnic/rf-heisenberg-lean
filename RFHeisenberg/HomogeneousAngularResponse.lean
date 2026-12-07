import RFHeisenberg.NormalFormCoefficients
import RFHeisenberg.QuarticTorqueField

/-! The cubic corrector as a homogeneous polynomial in the two *angular*
variables. Evaluating at four predetermined unit directions controls its
angular derivatives without differentiating any finite-volume estimate. -/
namespace RFHeisenberg
open Real Matrix MvPolynomial
noncomputable section
variable {d N : ℕ}

private abbrev AngleForm (n : ℕ) :=
  {P : MvPolynomial (Fin 2) ℝ // P.IsHomogeneous n}

private def linearForm (x y : ℝ) : AngleForm 1 :=
  ⟨C x * X 0 + C y * X 1, ((isHomogeneous_X ℝ (0:Fin 2)).C_mul _).add
    ((isHomogeneous_X ℝ (1:Fin 2)).C_mul _)⟩

private def matrixForm {α β : Type*} [Fintype α] (B : Matrix β α ℝ) {n : ℕ}
    (v : α → AngleForm n) (x : β) : AngleForm n :=
  ⟨∑ y, C (B x y)*(v y).1, IsHomogeneous.sum _ _ _ (fun y _ => (v y).2.C_mul _)⟩

private def angularEval (s : ℝ) := MvPolynomial.eval (![cos s,sin s] : Fin 2 → ℝ)

private theorem angularEval_matrix {α β : Type*} [Fintype α] (B : Matrix β α ℝ) {n : ℕ}
    (v : α → AngleForm n) (x : β) (s : ℝ) :
    angularEval s (matrixForm B v x).1 = (B *ᵥ fun y => angularEval s (v y).1) x := by
  simp [matrixForm,angularEval,Matrix.mulVec,dotProduct]

theorem low_angular_forms (g : Field d N) (μ : ℝ) (x : Site d N) :
    (∃ P : MvPolynomial (Fin 2) ℝ, P.IsHomogeneous 1 ∧ ∀ s,
      eval (![cos s,sin s] : Fin 2 → ℝ) P = (pinnedAngularJet g μ s).first x) ∧
    (∃ P : MvPolynomial (Fin 2) ℝ, P.IsHomogeneous 2 ∧ ∀ s,
      eval (![cos s,sin s] : Fin 2 → ℝ) P = (pinnedAngularJet g μ s).second x) := by
  let G := (angularOperator d N μ)⁻¹
  let f (y : Site d N) := linearForm (g y 0) (g y 1)
  let a (y : Site d N) := linearForm (g y 1) (-g y 0)
  let u := matrixForm G a
  let v := matrixForm G (fun y => (⟨-(f y).1*(u y).1,(f y).2.neg.mul (u y).2⟩ : AngleForm 2))
  have hf (s y) : angularEval s (f y).1 = longitudinal g s y := by
    simp [angularEval,f,linearForm,longitudinal]
  have ha (s y) : angularEval s (a y).1 = transverse g s y := by
    simp [angularEval,a,linearForm,transverse,add_comm]
  have hu (s y) : angularEval s (u y).1 = (pinnedAngularJet g μ s).first y := by
    simp only [u,angularEval_matrix,ha];rfl
  refine ⟨⟨(u x).1,(u x).2,fun s => hu s x⟩,⟨(v x).1,(v x).2,?_⟩⟩
  intro s
  change angularEval s (v x).1 = _
  simp only [v,angularEval_matrix,map_mul,map_neg,hf,hu]
  rfl

theorem angular_cubic_form (g : Field d N) (μ : ℝ) (x : Site d N) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.IsHomogeneous 3 ∧
      ∀ s : ℝ, eval (![cos s,sin s] : Fin 2 → ℝ) P = (pinnedAngularJet g μ s).third x := by
  let G := (angularOperator d N μ)⁻¹
  let B := pinnedIncidence d N
  let f (y : Site d N) := linearForm (g y 0) (g y 1)
  let a (y : Site d N) := linearForm (g y 1) (-g y 0)
  let u := matrixForm G a
  let v := matrixForm G (fun y => (⟨-(f y).1*(u y).1,(f y).2.neg.mul (u y).2⟩ : AngleForm 2))
  let grad := matrixForm B u
  let div := matrixForm Bᵀ (fun e => (⟨(grad e).1^3,(grad e).2.pow 3⟩ : AngleForm 3))
  let src (y : Site d N) : AngleForm 3 :=
    ⟨-(f y).1*(v y).1-C (1/2:ℝ)*((a y).1*(u y).1^2)+C (1/6:ℝ)*(div y).1+
      C (μ^2/6)*(u y).1^3,
     ((((f y).2.neg.mul (v y).2).sub (((a y).2.mul ((u y).2.pow 2)).C_mul _)).add
       ((div y).2.C_mul _)).add (((u y).2.pow 3).C_mul _)⟩
  refine ⟨(matrixForm G src x).1,(matrixForm G src x).2,?_⟩
  intro s
  have hf (y) : angularEval s (f y).1 = longitudinal g s y := by
    simp [angularEval,f,linearForm,longitudinal]
  have ha (y) : angularEval s (a y).1 = transverse g s y := by
    simp [angularEval,a,linearForm,transverse,add_comm]
  have hu (y) : angularEval s (u y).1 = (pinnedAngularJet g μ s).first y := by
    simp only [u,angularEval_matrix,ha];rfl
  have hv (y) : angularEval s (v y).1 = (pinnedAngularJet g μ s).second y := by
    simp only [v,angularEval_matrix,map_mul,map_neg,hf,hu]
    rfl
  have hg (e) : angularEval s (grad e).1 = pinnedGradient (pinnedAngularJet g μ s).first e := by
    simp only [grad,angularEval_matrix,hu,B,pinnedIncidence_mulVec]
  have hdiv (y) : angularEval s (div y).1 = cubicDivergence (pinnedAngularJet g μ s).first y := by
    simp only [div,angularEval_matrix,map_pow,hg];rfl
  change angularEval s (matrixForm G src x).1 = _
  rw [angularEval_matrix]
  change _ = (G *ᵥ thirdAngularSource μ (longitudinal g s) (transverse g s)
    (pinnedAngularJet g μ s).first (pinnedAngularJet g μ s).second) x
  congr 1
  funext y
  simp only [src,map_add,map_sub,map_mul,map_pow,map_neg,hf,hu,hv,ha,hdiv]
  simp only [angularEval,eval_C,thirdAngularSource]
  ring

/-- Group a genuine homogeneous cubic by the exponent of its sine
coordinate. There are precisely four possible monomial types. -/
theorem angular_cubic_monomials (P : MvPolynomial (Fin 2) ℝ) (hP : P.IsHomogeneous 3) :
    ∃ b : Fin 4 → ℝ, ∀ X Y : ℝ,
      eval (![X,Y] : Fin 2 → ℝ) P =
        b 0*X^3+b 1*X^2*Y+b 2*X*Y^2+b 3*Y^3 := by
  classical
  let b (j : Fin 4) := ∑ e ∈ P.support, if e 1 = j.val then P.coeff e else 0
  refine ⟨b,?_⟩
  intro X Y
  rw [eval_eq']
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [b,Finset.sum_mul, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hd : ∑ i, e i = 3 := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hn
    exact (Finsupp.mem_support_iff.mp he) (hP.coeff_eq_zero hn)
  rw [Fin.sum_univ_two] at hd
  have hcases : e 1=0 ∨ e 1=1 ∨ e 1=2 ∨ e 1=3 := by omega
  rcases hcases with h|h|h|h
  all_goals
    have h₀ : e 0 = 3 - e 1 := by omega
    simp [h₀,h]
    <;> ring

end
end RFHeisenberg
