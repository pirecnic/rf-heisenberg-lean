import RFHeisenberg.HomogeneousField
import RFHeisenberg.TorquePolynomial

/-! # The fourth torque as a homogeneous polynomial in the physical field

The variables are individual components at individual sites. All matrix
coefficients, including both types of pinned bonds, are deterministic.
-/

namespace RFHeisenberg
open MvPolynomial Matrix
open scoped Matrix
noncomputable section
variable {d N : ℕ}

private abbrev FieldForm (d N k : ℕ) :=
  {P : MvPolynomial (Site d N × Fin 2) ℝ // P.IsHomogeneous k}

namespace FieldForm
variable {m n : ℕ}

private def lin {α β : Type*} [Fintype α] (A : Matrix β α ℝ)
    (u : α → FieldForm d N n) (x : β) : FieldForm d N n :=
  ⟨∑ y, C (A x y) * (u y).1, IsHomogeneous.sum _ _ _ (fun y _ => (u y).2.C_mul _)⟩
private def coord (x : Site d N) (i : Fin 2) : FieldForm d N 1 :=
  ⟨X (x,i), isHomogeneous_X _ _⟩
private def scale (c : ℝ) (p : FieldForm d N n) : FieldForm d N n :=
  ⟨C c * p.1,p.2.C_mul _⟩
private def plus (p q : FieldForm d N n) : FieldForm d N n :=
  ⟨p.1 + q.1,p.2.add q.2⟩
private def times (p : FieldForm d N n) (q : FieldForm d N m) : FieldForm d N (n+m) :=
  ⟨p.1 * q.1,p.2.mul q.2⟩
private def power (p : FieldForm d N n) (k : ℕ) : FieldForm d N (n*k) :=
  ⟨p.1^k,p.2.pow k⟩

private theorem eval_lin {α β : Type*} [Fintype α] (A : Matrix β α ℝ)
    (u : α → FieldForm d N n) (x : β) (ξ : Field d N) :
    evalField (lin A u x).1 ξ = (A *ᵥ fun y => evalField (u y).1 ξ) x := by
  simp [lin,evalField,Matrix.mulVec,dotProduct]
private theorem eval_coord (x : Site d N) (i : Fin 2) (ξ : Field d N) :
    evalField (coord x i).1 ξ = ξ x i := by simp [coord,evalField]
private theorem eval_scale (c : ℝ) (p : FieldForm d N n) (ξ : Field d N) :
    evalField (scale c p).1 ξ = c * evalField p.1 ξ := by simp [scale,evalField]
private theorem eval_plus (p q : FieldForm d N n) (ξ : Field d N) :
    evalField (plus p q).1 ξ = evalField p.1 ξ + evalField q.1 ξ := by simp [plus,evalField]
private theorem eval_times (p : FieldForm d N n) (q : FieldForm d N m) (ξ : Field d N) :
    evalField (times p q).1 ξ = evalField p.1 ξ * evalField q.1 ξ := by simp [times,evalField]
private theorem eval_power (p : FieldForm d N n) (k : ℕ) (ξ : Field d N) :
    evalField (power p k).1 ξ = (evalField p.1 ξ)^k := by simp [power,evalField]
end FieldForm

open FieldForm

theorem exists_homogeneous_pair_sum (s : ℝ) (K : Site d N × Site d N → ℝ) :
    ∃ P : MvPolynomial (Site d N × Fin 2) ℝ, P.IsHomogeneous 2 ∧ ∀ ξ : Field d N,
      evalField P ξ = ∑ u, K u*(longitudinal ξ s u.1 * transverse ξ s u.2) := by
  let f (y : Site d N) := plus (scale (Real.cos s) (coord y 0)) (scale (Real.sin s) (coord y 1))
  let a (y : Site d N) := plus (scale (-Real.sin s) (coord y 0)) (scale (Real.cos s) (coord y 1))
  let P := lin (fun (_ : Unit) u => K u) (fun u => times (f u.1) (a u.2)) ()
  refine ⟨P.1,P.2,?_⟩
  intro ξ
  simp only [P,eval_lin,eval_times,f,a,eval_plus,eval_scale,eval_coord,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro u _
  unfold longitudinal transverse
  ring

theorem exists_homogeneous_angular_second (μ s : ℝ) (x : Site d N) :
    ∃ P : MvPolynomial (Site d N × Fin 2) ℝ, P.IsHomogeneous 2 ∧
      ∀ ξ : Field d N, evalField P ξ = (pinnedAngularJet ξ μ s).second x := by
  let G := (angularOperator d N μ)⁻¹
  let f (y : Site d N) := plus (scale (Real.cos s) (coord y 0)) (scale (Real.sin s) (coord y 1))
  let a (y : Site d N) := plus (scale (-Real.sin s) (coord y 0)) (scale (Real.cos s) (coord y 1))
  let v := lin G (fun y => scale (-1) (times (f y) (lin G a y)))
  refine ⟨(v x).1,(v x).2,?_⟩
  intro ξ
  have hf (y) : evalField (f y).1 ξ = longitudinal ξ s y := by
    simp only [f,eval_plus,eval_scale,eval_coord,longitudinal]; ring
  have ha (y) : evalField (a y).1 ξ = transverse ξ s y := by
    simp only [a,eval_plus,eval_scale,eval_coord,transverse]; ring
  simp only [v,eval_lin,eval_scale,eval_times,hf,ha,neg_one_mul]
  change (G *ᵥ _) x = (G *ᵥ secondAngularSource (longitudinal ξ s) (G *ᵥ transverse ξ s)) x
  congr 1
  funext y
  unfold secondAngularSource
  ring

theorem exists_homogeneous_angular_third (μ s : ℝ) (x : Site d N) :
    ∃ P : MvPolynomial (Site d N × Fin 2) ℝ, P.IsHomogeneous 3 ∧
      ∀ ξ : Field d N, evalField P ξ=(pinnedAngularJet ξ μ s).third x := by
  classical
  let f (y : Site d N) := plus (scale (Real.cos s) (coord y 0)) (scale (Real.sin s) (coord y 1))
  let a (y : Site d N) := plus (scale (-Real.sin s) (coord y 0)) (scale (Real.cos s) (coord y 1))
  let G := (angularOperator d N μ)⁻¹
  let u := lin G a
  choose V hV eV using exists_homogeneous_angular_second (d:=d) (N:=N) μ s
  let v (y : Site d N) : FieldForm d N 2 := ⟨V y,hV y⟩
  let B := pinnedIncidence d N
  let gradCube := lin Bᵀ (fun e => power (lin B u e) 3)
  let w := lin G (fun y => plus (plus (scale (-1) (times (f y) (v y)))
    (scale (-1/2) (times (a y) (power (u y) 2))))
    (plus (scale (1/6) (gradCube y)) (scale (μ^2/6) (power (u y) 3))))
  refine ⟨(w x).1,(w x).2,?_⟩
  intro ξ
  let h := pinnedAngularJet ξ μ s
  have hf (y) : evalField (f y).1 ξ=longitudinal ξ s y := by
    simp only [f,eval_plus,eval_scale,eval_coord,longitudinal];ring
  have ha (y) : evalField (a y).1 ξ=transverse ξ s y := by
    simp only [a,eval_plus,eval_scale,eval_coord,transverse];ring
  have hu (y) : evalField (u y).1 ξ=h.first y := by simp only [u,eval_lin,ha,h,pinnedAngularJet,G]
  have hv (y) : evalField (v y).1 ξ=h.second y := eV y ξ
  simp only [w,gradCube,eval_lin,eval_plus,eval_scale,eval_times,eval_power,hf,ha,hu,hv,B,pinnedIncidence_mulVec]
  change (G *ᵥ _) x=(G *ᵥ thirdAngularSource μ (longitudinal ξ s) (transverse ξ s) h.first h.second) x
  congr 1
  funext y
  unfold thirdAngularSource cubicDivergence
  ring

/-- There is one polynomial for each observation site and angle. Its
evaluation agrees with coefficient extraction in the solved angular jet. -/
theorem exists_homogeneous_fourth_torque (μ s : ℝ) (x : Site d N) :
    ∃ P : MvPolynomial (Site d N × Fin 2) ℝ, P.IsHomogeneous 4 ∧
    ∀ ξ : Field d N, evalField P ξ =
      (torqueJet ξ μ s (pinnedAngularJet ξ μ s) x).coeff 4 := by
  let B := pinnedIncidence d N
  let G := (angularOperator d N μ)⁻¹
  let f (y : Site d N) := plus (scale (Real.cos s) (coord y 0)) (scale (Real.sin s) (coord y 1))
  let a (y : Site d N) := plus (scale (-Real.sin s) (coord y 0)) (scale (Real.cos s) (coord y 1))
  let u := lin G a
  let v := lin G (fun y => scale (-1) (times (f y) (u y)))
  let gradCube := lin Bᵀ (fun e => power (lin B u e) 3)
  let w := lin G (fun y => plus (plus (scale (-1) (times (f y) (v y)))
    (scale (-1/2) (times (a y) (power (u y) 2))))
    (plus (scale (1/6) (gradCube y)) (scale (μ^2/6) (power (u y) 3))))
  let edge := lin Bᵀ (fun e => scale (-1/2) (times (power (lin B u e) 2) (lin B v e)))
  let P : FieldForm d N 4 := plus
    (plus (plus (edge x) (scale (-μ^2/2) (times (power (u x) 2) (v x)))) (times (f x) (w x)))
    (plus (times (times (a x) (u x)) (v x)) (scale (-1/6) (times (f x) (power (u x) 3))))
  refine ⟨P.1,P.2,?_⟩
  intro ξ
  let h := pinnedAngularJet ξ μ s
  have hf (y) : evalField (f y).1 ξ = longitudinal ξ s y := by
    simp only [f,eval_plus,eval_scale,eval_coord,longitudinal]
    ring
  have ha (y) : evalField (a y).1 ξ = transverse ξ s y := by
    simp only [a,eval_plus,eval_scale,eval_coord,transverse]
    ring
  have hu (y) : evalField (u y).1 ξ = h.first y := by
    simp only [u,eval_lin,ha,h,pinnedAngularJet,G]
  have hv (y) : evalField (v y).1 ξ = h.second y := by
    simp only [v,eval_lin,eval_scale,eval_times,hf,hu,neg_one_mul]
    change (G *ᵥ _) y = (G *ᵥ secondAngularSource (longitudinal ξ s) h.first) y
    apply congrArg (fun b : Site d N → ℝ => (G *ᵥ b) y)
    funext z
    change -(longitudinal ξ s z * h.first z) = -(longitudinal ξ s z) * h.first z
    ring
  have hw (y) : evalField (w y).1 ξ = h.third y := by
    simp only [w,gradCube,eval_lin,eval_scale,eval_plus,eval_times,eval_power,
      hf,ha,hu,hv,B,pinnedIncidence_mulVec]
    change (G *ᵥ _) y = (G *ᵥ thirdAngularSource μ (longitudinal ξ s)
      (transverse ξ s) h.first h.second) y
    congr 1
    funext z
    unfold thirdAngularSource cubicDivergence
    ring
  rw [torqueJet_fourth]
  change evalField P.1 ξ = (∑ e, pinnedIncidence d N e x *
    (-((pinnedGradient h.first e)^2*pinnedGradient h.second e/2))) - μ^2*(h.first x)^2*h.second x/2 +
    longitudinal ξ s x*h.third x + transverse ξ s x*h.first x*h.second x -
      longitudinal ξ s x*(h.first x)^3/6
  simp only [P,edge,eval_plus,eval_times,eval_power,eval_scale,eval_lin,hu,hv,hw,hf,ha,B,
    pinnedIncidence_mulVec]
  have hedge : ((pinnedIncidence d N)ᵀ *ᵥ
      fun e => (-1/2:ℝ)*((pinnedGradient h.first e)^2*pinnedGradient h.second e)) x =
      ∑ e, pinnedIncidence d N e x * (-((pinnedGradient h.first e)^2*pinnedGradient h.second e/2)) := by
    apply Finset.sum_congr rfl
    intro e _
    change pinnedIncidence d N e x * _ = _
    ring
  rw [hedge]
  ring

end
end RFHeisenberg
