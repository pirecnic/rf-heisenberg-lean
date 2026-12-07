import RFHeisenberg.LocalSecondKernel
import RFHeisenberg.SquarePolynomialMoments
import RFHeisenberg.QuarticTorqueField

/-! # Orthogonality of the two-coordinate bilinear expansion

These identities use the independent Cartesian coordinates of the square
law. They hold when the two coordinates in a bilinear monomial are read
at the same physical site as well.
-/
namespace RFHeisenberg
open MeasureTheory ProbabilityTheory
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cartesianBilinear (A : ι → ι → ℝ) (g : ι → Fin 2 → ℝ) :=
  ∑ y, ∑ z, A y z * (g y 0 * g z 1)

private def siteMoment (z w : ι) (x : ι) : ℕ :=
  (if x=z then 1 else 0)+(if x=w then 1 else 0)

private theorem prod_two_coords (g : ι → ℝ) (z w : ι) :
    (∏ x, (g x)^(siteMoment z w x))=g z*g w := by
  have h (v x : ι) : g x ^ (if x=v then 1 else 0 : ℕ) = if x=v then g x else 1 := by
    split_ifs <;> simp
  simp only [siteMoment,pow_add,h,Finset.prod_mul_distrib]
  simp

private theorem product_coordinate_moment (z w : ι) :
    (∏ y, scalarMoment (siteMoment z w y)) = if z=w then 1/3 else 0 := by
  have h₀ : scalarMoment 0=1 := by
    letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
    simp [scalarMoment]
  have h₁ : scalarMoment 1=0 := by simp [scalarMoment,integral_id_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)]
  have h₂ : scalarMoment 2=1/3 := by
    simpa [scalarMoment] using integral_sq_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  by_cases h : z=w
  · subst w
    simp only [if_true]
    rw [Finset.prod_eq_single z]
    · simp [siteMoment,h₂]
    · intro y _ hy
      simp [siteMoment,hy,h₀]
    · simp
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ z)
    simp [siteMoment,h,h₁]

theorem cartesian_pair_covariance (i j k l : ι) :
    (∫ g : ι → Fin 2 → ℝ, (g i 0*g j 1)*(g k 0*g l 1) ∂squareFieldLaw ι 1) =
      if i=k ∧ j=l then 1/9 else 0 := by
  let a : ι×Fin 2 → ℕ := fun v => if v.2=0 then siteMoment i k v.1 else siteMoment j l v.1
  have h0 (x : ι) : a (x,0)=siteMoment i k x := by simp [a]
  have h1 (x : ι) : a (x,1)=siteMoment j l x := by simp [a]
  have he (g : ι → Fin 2 → ℝ) : fieldMonomial a g = (g i 0*g j 1)*(g k 0*g l 1) := by
    simp only [fieldMonomial,Fin.prod_univ_two,h0,h1,Finset.prod_mul_distrib]
    rw [prod_two_coords (fun x => g x 0), prod_two_coords (fun x => g x 1)]
    ring
  simp_rw [← he]
  rw [integral_fieldMonomial,Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two,h0,h1,Finset.prod_mul_distrib,product_coordinate_moment]
  by_cases h : i=k <;> by_cases h' : j=l <;> simp [h,h'] <;> norm_num

theorem cartesian_coordinate_covariance (i j : ι) (k : Fin 2) :
    (∫ g : ι → Fin 2 → ℝ, g i k*g j k ∂squareFieldLaw ι 1) = if i=j then 1/3 else 0 := by
  let a : ι×Fin 2 → ℕ := fun v => if v.2=k then siteMoment i j v.1 else 0
  have he (g : ι → Fin 2 → ℝ) : fieldMonomial a g=g i k*g j k := by
    unfold fieldMonomial
    have inner (x) : (∏ u : Fin 2, (g x u)^(a (x,u)))=(g x k)^(siteMoment i j x) := by
      fin_cases k <;> simp [Fin.prod_univ_two,a]
    simp_rw [inner]
    exact prod_two_coords (fun x => g x k) i j
  simp_rw [← he]
  rw [integral_fieldMonomial,Fintype.prod_prod_type]
  have h₀ : scalarMoment 0=1 := by
    letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
    simp [scalarMoment]
  fin_cases k <;> simp [Fin.prod_univ_two,a,h₀,product_coordinate_moment]

private theorem square_sum_expansion {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ x, f x)^2 = ∑ x, ∑ y, f x*f y := by rw [sq,Finset.sum_mul]; simp only [Finset.mul_sum]

theorem cartesian_linear_square (a : ι → ℝ) (k : Fin 2) :
    (∫ g : ι → Fin 2 → ℝ, (∑ x, a x*g x k)^2 ∂squareFieldLaw ι 1) =
      (1/3)*∑ x, (a x)^2 := by
  let ν := squareFieldLaw ι 1
  have hint (i j : ι) : Integrable (fun g : ι → Fin 2 → ℝ => (a i*a j)*(g i k*g j k)) ν :=
    integrable_continuous_square (by norm_num) (by fun_prop)
  simp_rw [square_sum_expansion,show ∀ (g : ι → Fin 2 → ℝ) (i j : ι),
    a i*g i k*(a j*g j k)=(a i*a j)*(g i k*g j k) by intros;ring]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hint _ j),integral_const_mul]
  dsimp only [ν]
  simp_rw [cartesian_coordinate_covariance]
  simp [mul_ite,Finset.mul_sum,pow_two,mul_comm,mul_left_comm]

theorem cartesian_bilinear_square (A : ι → ι → ℝ) :
    (∫ g : ι → Fin 2 → ℝ, (cartesianBilinear A g)^2 ∂squareFieldLaw ι 1) =
      (1/9)*∑ i, ∑ j, (A i j)^2 := by
  let ν := squareFieldLaw ι 1
  let f (u : ι×ι) (g : ι → Fin 2 → ℝ) := g u.1 0*g u.2 1
  let b (u : ι×ι) := A u.1 u.2
  have hB (g) : cartesianBilinear A g = ∑ u, b u*f u g := by simp [cartesianBilinear,b,f,Fintype.sum_prod_type]
  have hInt (u v : ι×ι) : Integrable (fun g => (b u*b v)*(f u g*f v g)) ν :=
    integrable_continuous_square (by norm_num) (by unfold f;fun_prop)
  have hcov (u v : ι×ι) : (∫ g, f u g*f v g ∂ν) = if u=v then 1/9 else 0 := by
    simpa only [Prod.ext_iff] using cartesian_pair_covariance u.1 u.2 v.1 v.2
  simp_rw [hB,square_sum_expansion,show ∀ g (u v : ι×ι), b u*f u g*(b v*f v g)=
    (b u*b v)*(f u g*f v g) by intros; ring]
  rw [integral_finset_sum _ (fun u _ => integrable_finset_sum _ (fun v _ => hInt u v))]
  simp_rw [integral_finset_sum _ (fun v _ => hInt _ v),integral_const_mul,hcov]
  simp [b,mul_ite,Finset.mul_sum,Fintype.sum_prod_type,pow_two,mul_comm,mul_left_comm]

theorem cartesian_bilinear_even_moment {d N : ℕ} (A : Site d N → Site d N → ℝ) (v : ℕ) :
    (∫ g : Field d N, (cartesianBilinear A g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤
      ((coordinateDamping v)⁻¹^4 * ((1/9)*∑ i, ∑ j, (A i j)^2))^(v+1) := by
  obtain ⟨P,hP,he⟩ := exists_homogeneous_pair_sum (d:=d) (N:=N) 0 (fun u => A u.1 u.2)
  have h (g : Field d N) : evalField P g=cartesianBilinear A g := by
    rw [he,cartesianBilinear,Fintype.sum_prod_type]
    simp [longitudinal,transverse]
  have H := square_polynomial_even_moment P 2 hP.totalDegree_le (by decide) v
  dsimp only at H
  simpa only [h,cartesian_bilinear_square] using H

end
end RFHeisenberg
