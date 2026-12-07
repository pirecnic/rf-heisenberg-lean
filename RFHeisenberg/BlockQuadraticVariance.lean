import RFHeisenberg.BlockQuadraticCoefficient
import RFHeisenberg.SquareFieldVariance
import RFHeisenberg.CartesianBilinear
import RFHeisenberg.PhysicalFirstMoment

/-! Centered moments of the two independent Cartesian copies of a quadratic
form. The kernel need not be symmetric; the physical field term restricts
the row of the pinned Green matrix to the block in (CB.1). -/
namespace RFHeisenberg
noncomputable section
open MeasureTheory Matrix MvPolynomial
variable {ι : Type*} [Fintype ι]

def planarQuadratic (A : ι → ι → ℝ) (g : ι → Fin 2 → ℝ) :=
  ∑ k : Fin 2, ∑ i, ∑ j, A i j*(g i k*g j k)

private def planarQuadraticPoly (A : ι → ι → ℝ) : MvPolynomial (ι × Fin 2) ℝ :=
  ∑ k : Fin 2, ∑ i, ∑ j, C (A i j)*(X (i,k)*X (j,k))

private theorem planarQuadraticPoly_eval (A : ι → ι → ℝ) (g : ι → Fin 2 → ℝ) :
    evalField (planarQuadraticPoly A) g=planarQuadratic A g := by
  simp [evalField,planarQuadraticPoly,planarQuadratic]

private theorem planarQuadraticPoly_degree (A : ι → ι → ℝ) :
    (planarQuadraticPoly A).totalDegree ≤ 2 := by
  apply IsHomogeneous.totalDegree_le
  apply IsHomogeneous.sum;intro k _
  apply IsHomogeneous.sum;intro i _
  apply IsHomogeneous.sum;intro j _
  exact ((isHomogeneous_X ℝ (i,k)).mul (isHomogeneous_X ℝ (j,k))).C_mul _

private theorem planarQuadraticPoly_grad (A : ι → ι → ℝ) (x : ι) (k : Fin 2) (g : ι → Fin 2 → ℝ) :
    evalField (pderiv (x,k) (planarQuadraticPoly A)) g=∑ j,(A x j + A j x)*g j k := by
  classical
  have hterm (i j : ι) (l : Fin 2) :
      evalField (pderiv (x,k) (C (A i j)*(X (i,l)*X (j,l)))) g =
      if l=k then (if i=x then A i j*g j k else 0)+(if j=x then A i j*g i k else 0) else 0 := by
    by_cases hl : l=k
    · subst l
      by_cases hi : i=x <;> by_cases hj : j=x <;>
        simp [evalField,pderiv_X,hi,hj,mul_add]
    · simp [evalField,pderiv_X,hl]
  unfold planarQuadraticPoly
  simp only [map_sum]
  unfold evalField at *
  simp only [map_sum,hterm]
  simp_rw [Finset.sum_ite_irrel]
  simp [Finset.sum_add_distrib,add_mul]

theorem planarQuadratic_variance_le (A : ι → ι → ℝ) :
    let ν := squareFieldLaw ι 1
    (∫ g, (planarQuadratic A g-∫ h,planarQuadratic A h ∂ν)^2 ∂ν) ≤
      (8/3:ℝ)*∑ i,∑ j,(A i j)^2 := by
  classical
  intro ν
  have H := physical_polynomial_poincare (planarQuadraticPoly A) ((planarQuadraticPoly_degree A).trans (by decide))
  dsimp only at H
  simp only [planarQuadraticPoly_eval,Fintype.sum_prod_type,planarQuadraticPoly_grad,cartesian_linear_square,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  apply H.trans
  have h (i j) : (A i j+A j i)^2≤2*((A i j)^2+(A j i)^2) := by nlinarith only [sq_nonneg (A i j-A j i)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ => h i j
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hh ⊢
  rw [Finset.sum_comm (f:=fun i j => A j i^2)] at hh
  linarith only [hh]

theorem planarQuadratic_even_moment (A : ι → ι → ℝ) (v : ℕ) :
    let ν := squareFieldLaw ι 1
    (∫ g, (planarQuadratic A g-∫ h,planarQuadratic A h ∂ν)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^4*((8/3:ℝ)*∑ i,∑ j,(A i j)^2))^(v+1) := by
  classical
  intro ν
  let c := ∫ h,planarQuadratic A h ∂ν
  let Q := planarQuadraticPoly A+C (-c)
  have hd : Q.totalDegree≤2 := (totalDegree_add ..).trans (max_le (planarQuadraticPoly_degree A) (by simp))
  have hQ (g) : evalField Q g=planarQuadratic A g-c := by
    change eval _ (_+_) = _
    rw [map_add,eval_C]
    change evalField (planarQuadraticPoly A) g+ -c=_
    rw [planarQuadraticPoly_eval,sub_eq_add_neg]
  have hρ := (coordinateDamping_pos v).le
  have H := square_polynomial_even_moment Q 2 hd (by decide) v
  dsimp only at H
  simp only [hQ] at H
  apply H.trans
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg fun h => sq_nonneg _))
  exact mul_le_mul_of_nonneg_left (planarQuadratic_variance_le A) (by positivity)

variable {d N : ℕ}
private def blockFieldKernel (μ : ℝ) (P : Finset (Site d N)) (i j : Site d N) :=
  if i∈P then -(angularOperator d N μ)⁻¹ i j/2 else 0

theorem block_field_eq_matrix (G : Matrix (Site d N) (Site d N) ℝ)
    (P : Finset (Site d N)) (g : Field d N) :
    let Z (k : Fin 2) := G *ᵥ (fun y => g y k)
    (0-(∑ x∈P,(g x 0*Z 0 x+g x 1*Z 1 x))/2)=
      planarQuadratic (fun i j => if i∈P then -G i j/2 else 0) g := by
  classical
  intro Z
  let A (i j : Site d N) := if i∈P then -G i j/2 else 0
  have hf : (Finset.univ.filter fun i => i∈P)=P := by ext; simp
  have h (k : Fin 2) : (∑ i, ∑ j, A i j*(g i k*g j k))=
      -(∑ i∈P, g i k*(G *ᵥ fun y => g y k) i)/2 := by
    simp only [A,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
      ←Finset.sum_filter,hf]
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,←Finset.sum_neg_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  change _=planarQuadratic A g
  simp only [planarQuadratic,Fin.sum_univ_two,h,Finset.sum_add_distrib,Z]
  ring

private theorem block_field_eq (μ : ℝ) (P : Finset (Site d N)) (g : Field d N) :
    blockQuadraticField μ g P=planarQuadratic (blockFieldKernel μ P) g :=
  block_field_eq_matrix (angularOperator d N μ)⁻¹ P g

private theorem blockFieldKernel_square (hd : 5≤d) (μ : ℝ) (P : Finset (Site d N)) :
    (∑ i,∑ j,(blockFieldKernel μ P i j)^2)≤(5.2/4)*P.card := by
  classical
  have hrow (i : Site d N) : (∑ j,((angularOperator d N μ)⁻¹ i j)^2)≤5.2 :=
    physical_weights_square hd (sq_nonneg μ) i
  have h : (∑ i∈P,∑ j,((angularOperator d N μ)⁻¹ i j)^2) ≤ (P.card:ℝ)*5.2 := by
    convert Finset.sum_le_sum (s:=P) (fun i _ => hrow i) using 1
    simp [nsmul_eq_mul]
  have hf : (Finset.univ.filter fun i => i∈P)=P := by ext;simp
  simp only [blockFieldKernel,ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_irrel,Finset.sum_const_zero,
    ←Finset.sum_filter,hf,div_pow,neg_sq,←Finset.sum_div]
  linarith only [h]

/-- Uniform variance bound for the site part of (CB.1), for the actual
Dirichlet Green matrix and arbitrary subsets, including boundary sites. -/
theorem blockQuadraticField_variance (hd : 5≤d) (μ : ℝ) (P : Finset (Site d N)) :
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, (blockQuadraticField μ g P-∫ h, blockQuadraticField μ h P ∂ν)^2 ∂ν) ≤ 4*P.card := by
  intro ν
  simp_rw [block_field_eq]
  have H := planarQuadratic_variance_le (blockFieldKernel μ P)
  apply H.trans
  have h := blockFieldKernel_square hd μ P
  linarith only [h, Nat.cast_nonneg (α:=ℝ) P.card]

theorem blockQuadraticField_even_moment (hd : 5≤d) (μ : ℝ) (P : Finset (Site d N)) (v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, (blockQuadraticField μ g P-∫ h, blockQuadraticField μ h P ∂ν)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^4*(4*P.card))^(v+1) := by
  intro ν
  simp_rw [block_field_eq]
  apply (planarQuadratic_even_moment (blockFieldKernel μ P) v).trans
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := blockFieldKernel_square hd μ P
  linarith only [h, Nat.cast_nonneg (α:=ℝ) P.card]

private theorem interchange_three {α β γ : Type*}
    (s : Finset α) (t : Finset β) (u : Finset γ) (F : α → β → γ → ℝ) :
    (∑ x∈s,∑ y∈t,∑ z∈u,F x y z) = ∑ z∈u,∑ x∈s,∑ y∈t,F x y z := by
  have h x : (∑ y∈t,∑ z∈u,F x y z)=∑ z∈u,∑ y∈t,F x y z := Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

/-- The squared Hilbert–Schmidt norm of a sum of outer products equals
the squared inner products of its rows, with both rows in the assigned set. -/
theorem quadratic_outer_square_sum {κ : Type*} (edges : Finset κ) (K : κ → ι → ℝ) :
    (∑ i, ∑ j, (∑ e ∈ edges,K e i*K e j)^2) =
      ∑ e∈edges,∑ f∈edges,(∑ j,K e j*K f j)^2 := by
  let b i j e f := (K e i*K f i)*(K e j*K f j)
  have h i j : (∑ e ∈ edges,K e i*K e j)^2=∑ e∈edges,∑ f∈edges,b i j e f := by
    rw [sq,Finset.sum_mul]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => by dsimp [b];ring))
  have hf e f : (∑ i,∑ j,b i j e f)=(∑ j,K e j*K f j)^2 := by
    rw [sq,Finset.sum_mul];simp only [Finset.mul_sum,b]
  simp_rw [h]
  rw [interchange_three Finset.univ Finset.univ edges]
  apply Finset.sum_congr rfl
  intro e _
  rw [interchange_three Finset.univ Finset.univ edges]
  exact Finset.sum_congr rfl (fun f _ => hf e f)

def blockExchangeKernel (μ : ℝ) (edges : Finset (PinnedEdgeSlot d N)) (i j : Site d N) :=
  let K := pinnedIncidence d N*(angularOperator d N μ)⁻¹
  (∑ e∈edges,K e i*K e j)/4

theorem block_exchange_eq_matrix (G : Matrix (Site d N) (Site d N) ℝ)
    (edges : Finset (PinnedEdgeSlot d N)) (g : Field d N) :
    let Z (k : Fin 2) := G *ᵥ (fun y => g y k)
    let K := pinnedIncidence d N*G
    (∑ e∈edges,((pinnedGradient (Z 0) e)^2+(pinnedGradient (Z 1) e)^2))/4=
      planarQuadratic (fun i j => (∑ e∈edges,K e i*K e j)/4) g := by
  intro Z K'
  let K := pinnedIncidence d N*G
  let A i j := (∑ e∈edges,K e i*K e j)/4
  let z (k : Fin 2) e := pinnedGradient (G *ᵥ fun y => g y k) e
  have hz (k) (e) : z k e=∑ i,K e i*g i k := by
    dsimp only [z]
    rw [←pinnedIncidence_mulVec,Matrix.mulVec_mulVec]
    rfl
  have he (k e) : (∑ i,∑ j,(K e i*K e j)*(g i k*g j k))=(z k e)^2 := by
    rw [hz,sq,Finset.sum_mul]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have h (k : Fin 2) : (∑ i,∑ j,A i j*(g i k*g j k))=
      (∑ e∈edges,(z k e)^2)/4 := by
    simp only [A,div_mul_eq_mul_div,Finset.sum_mul,←Finset.sum_div]
    apply congrArg (· / (4:ℝ))
    rw [interchange_three Finset.univ Finset.univ edges]
    exact Finset.sum_congr rfl fun e _ => he k e
  change _=planarQuadratic A g
  simp only [planarQuadratic,Fin.sum_univ_two,h,Finset.sum_add_distrib,z,Z]
  ring

theorem block_exchange_eq (μ : ℝ) (edges : Finset (PinnedEdgeSlot d N)) (g : Field d N) :
    blockQuadraticExchange μ g edges=planarQuadratic (blockExchangeKernel μ edges) g :=
  block_exchange_eq_matrix (angularOperator d N μ)⁻¹ edges g

theorem blockQuadraticExchange_hilbert_moment (μ : ℝ) (edges : Finset (PinnedEdgeSlot d N)) (v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    let K := pinnedIncidence d N*(angularOperator d N μ)⁻¹
    (∫ g, (blockQuadraticExchange μ g edges-∫ h, blockQuadraticExchange μ h edges ∂ν)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^4*((∑ e∈edges,∑ f∈edges,(∑ j,K e j*K f j)^2)/6))^(v+1) := by
  intro ν K
  simp_rw [block_exchange_eq]
  apply (planarQuadratic_even_moment (blockExchangeKernel μ edges) v).trans_eq
  have h : (∑ i,∑ j,(blockExchangeKernel μ edges i j)^2)=
      (∑ e∈edges,∑ f∈edges,(∑ j,K e j*K f j)^2)/16 := by
    simp only [blockExchangeKernel,div_pow,←Finset.sum_div,quadratic_outer_square_sum]
    norm_num [K]
  rw [h];ring

/-- The entire coefficient from (CB.1) is centered in the same field sample.
No independence between its site and bond terms is required. -/
theorem blockQuadraticCoefficient_hilbert_moment (hd : 5≤d) (μ : ℝ) (P : Finset (Site d N))
    (edges : Finset (PinnedEdgeSlot d N)) (v : ℕ) :
    let ν := squareFieldLaw (Site d N) 1
    let K := pinnedIncidence d N*(angularOperator d N μ)⁻¹
    let Q (g : Field d N) := blockQuadraticField μ g P+blockQuadraticExchange μ g edges
    (∫ g, (Q g-∫ h, Q h ∂ν)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^4*(7*P.card+(∑ e∈edges,∑ f∈edges,(∑ j,K e j*K f j)^2)/3))^(v+1) := by
  intro ν K Q
  let A := blockFieldKernel μ P
  let B := blockExchangeKernel μ edges
  let S := ∑ e∈edges,∑ f∈edges,(∑ j,K e j*K f j)^2
  have hq (g) : Q g=planarQuadratic (fun i j => A i j+B i j) g := by
    simp only [Q,block_field_eq,block_exchange_eq,planarQuadratic,A,B,add_mul,Finset.sum_add_distrib]
  simp_rw [hq]
  apply (planarQuadratic_even_moment _ v).trans
  have hρ := (coordinateDamping_pos v).le
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hAB := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    (show (A i j+B i j)^2≤2*((A i j)^2+(B i j)^2) by nlinarith only [sq_nonneg (A i j-B i j)])
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hAB
  have hb : (∑ i, ∑ j,(B i j)^2)=S/16 := by
    simp only [B,blockExchangeKernel,div_pow,←Finset.sum_div,quadratic_outer_square_sum]
    norm_num [S,K]
  have ha : (∑ i, ∑ j,(A i j)^2)≤(5.2/4)*P.card := blockFieldKernel_square hd μ P
  change _≤7*(P.card:ℝ)+S/3
  linarith only [ha,hb,hAB,Nat.cast_nonneg (α:=ℝ) P.card]

end
end RFHeisenberg
