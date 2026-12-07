import RFHeisenberg.UniformCoordinatePoincare
import RFHeisenberg.PowerRemainder

/-! # The one-coordinate contraction in the moment argument of (NF.2)

Five orthogonal polynomials bound point evaluations by the uniform L²
norm on [-1,1]. Damping the centered part then gives a contraction from
the second moment to any prescribed even moment in this coordinate.
-/

namespace RFHeisenberg
open MeasureTheory ProbabilityTheory Set Polynomial
open scoped Polynomial
noncomputable section

def legendreQuartic : Fin 5 → ℝ[X] :=
  ![1,X,C (1/2:ℝ)*(C 3*X^2-1), C (1/2:ℝ)*(C 5*X^3-C 3*X),
    C (1/8:ℝ)*(C 35*X^4-C 30*X^2+C 3)]

theorem legendreQuartic_orthogonal (i j : Fin 5) :
    (∫ x : ℝ, (legendreQuartic i).eval x * (legendreQuartic j).eval x
       ∂fieldCoordinateLaw 1) = if i=j then (1:ℝ)/(2*(i.val:ℝ)+1) else 0 := by
  have h (i : Fin 5) : (legendreQuartic i).natDegree ≤ 4 := by
    fin_cases i <;> simp [legendreQuartic] <;> compute_degree <;> norm_num
  have hdeg : (legendreQuartic i * legendreQuartic j).natDegree ≤
      (legendreQuartic i).natDegree + (legendreQuartic j).natDegree := Polynomial.natDegree_mul_le
  rw [show (fun x : ℝ => (legendreQuartic i).eval x * (legendreQuartic j).eval x) =
    (fun x : ℝ => (legendreQuartic i * legendreQuartic j).eval x) by simp,
    degree_eight_integral _ (by have := h i; have := h j; omega)]
  have hc (W Q : ℝ[X]) (n : ℕ) : (W*Q).coeff n =
      ∑ k ∈ Finset.range (n+1), W.coeff k * Q.coeff (n-k) := by
    rw [coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => W.coeff i * Q.coeff j) n
  simp only [hc,Finset.sum_range_succ,Finset.sum_range_zero]
  fin_cases i <;> fin_cases j <;>
    norm_num [legendreQuartic,coeff_C_mul,coeff_sub,coeff_add,coeff_X_pow,coeff_X,
      coeff_one,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow]

def legendreCoefficients (A : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![A 0 + A 2/3 + A 4/5, A 1 + 3*A 3/5, 2*A 2/3+4*A 4/7, 2*A 3/5, 8*A 4/35]

theorem quartic_legendre_expansion (A : Fin 5 → ℝ) (x : ℝ) :
    (quarticCoordinate A).eval x = ∑ i, legendreCoefficients A i * (legendreQuartic i).eval x := by
  simp [quarticCoordinate,legendreCoefficients,legendreQuartic,Fin.sum_univ_succ]
  ring

def legendreSum (b : Fin 5 → ℝ) (x : ℝ) := ∑ i, b i * (legendreQuartic i).eval x

theorem legendreSum_second_moment (b : Fin 5 → ℝ) :
    (∫ x, (legendreSum b x)^2 ∂fieldCoordinateLaw 1) = ∑ i, b i^2/(2*(i.val:ℝ)+1) := by
  have hint (i j : Fin 5) : Integrable (fun x : ℝ =>
      (b i*b j)*((legendreQuartic i).eval x * (legendreQuartic j).eval x)) (fieldCoordinateLaw 1) :=
    integrable_continuous_unit_coordinate (continuous_const.mul ((legendreQuartic i).continuous.mul (legendreQuartic j).continuous))
  have he (x) : (legendreSum b x)^2 = ∑ i, ∑ j,
      (b i*b j)*((legendreQuartic i).eval x * (legendreQuartic j).eval x) := by
    simp only [legendreSum,pow_two,Finset.sum_mul,Finset.mul_sum]
    congr 1; funext i; congr 1; funext j; ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hint i j)]
  simp_rw [integral_const_mul,legendreQuartic_orthogonal]
  simp [mul_ite,pow_two,div_eq_mul_inv]

private theorem basis_bound (i : Fin 5) {x : ℝ} (hx : |x| ≤ 1) :
    |(legendreQuartic i).eval x| ≤ 9 := by
  have h (n : ℕ) := abs_le.mp (show |x^n| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx)
  have hx' := abs_le.mp hx
  rw [abs_le]
  fin_cases i <;> constructor <;> norm_num [legendreQuartic] <;>
    linarith only [hx'.1,hx'.2,(h 2).1,(h 2).2,(h 3).1,(h 3).2,(h 4).1,(h 4).2]

theorem legendreSum_point_bound (b : Fin 5 → ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    (legendreSum b x)^2 ≤ 18225 * (∫ z, (legendreSum b z)^2 ∂fieldCoordinateLaw 1) := by
  have hc (i : Fin 5) : (b i)^2 ≤ 9*(∫ z, (legendreSum b z)^2 ∂fieldCoordinateLaw 1) := by
    rw [legendreSum_second_moment]
    let a (i : Fin 5) := b i^2/(2*(i.val:ℝ)+1)
    have han (j) : 0 ≤ a j := by dsimp [a]; positivity
    have hi := Finset.single_le_sum (s := Finset.univ) (fun j _ => han j) (Finset.mem_univ i)
    have hi' : (i.val:ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
    calc (b i)^2 = (2*(i.val:ℝ)+1)*a i := by dsimp [a]; field_simp
         _ ≤ 9*a i := mul_le_mul_of_nonneg_right (by linarith) (han i)
         _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
  have hterm (i : Fin 5) : (b i*(legendreQuartic i).eval x)^2 ≤
      729*(∫ z, (legendreSum b z)^2 ∂fieldCoordinateLaw 1) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (basis_bound i hx) 2
    rw [sq_abs] at hsq
    have hprod := mul_le_mul_of_nonneg_left hsq (sq_nonneg (b i))
    rw [mul_pow]
    nlinarith only [hprod,hc i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ : Finset (Fin 5))
    (fun _ => (1:ℝ)) (fun i => b i*(legendreQuartic i).eval x)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hcs
  unfold legendreSum
  norm_num only [Nat.cast_ofNat] at hsum hcs
  change (∑ i, b i*(legendreQuartic i).eval x)^2 ≤ 18225*(∫ z, (legendreSum b z)^2 ∂fieldCoordinateLaw 1)
  linarith only [hsum,hcs]

def dampingConstant (v : ℕ) : ℝ := ((2*v+2:ℕ):ℝ)*(2*v+1:ℕ)*(136:ℝ)^(2*v)
def coordinateDamping (v : ℕ) : ℝ := 1/(1+dampingConstant v)

theorem damped_coordinate_normalized (v : ℕ) (a : ℝ) (b : Fin 5 → ℝ)
    (hc : (∫ x, legendreSum b x ∂fieldCoordinateLaw 1) = 0)
    (hn : a^2 + (∫ x, (legendreSum b x)^2 ∂fieldCoordinateLaw 1) = 1) :
    (∫ x, (a + coordinateDamping v * legendreSum b x)^(2*v+2) ∂fieldCoordinateLaw 1) ≤ 1 := by
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  let g := legendreSum b
  let m := ∫ x, (g x)^2 ∂fieldCoordinateLaw 1
  let C := dampingConstant v
  let r := coordinateDamping v
  have hg : Continuous g := continuous_finset_sum _ (fun i _ =>
    continuous_const.mul (legendreQuartic i).continuous)
  have hmn : 0 ≤ m := integral_nonneg (fun x => sq_nonneg (g x))
  change a^2+m=1 at hn
  have ha : |a| ≤ 1 := by nlinarith only [sq_abs a,hn,hmn,abs_nonneg a]
  have hC : 0 ≤ C := by dsimp [C,dampingConstant]; positivity
  have hr : 0 < r := by change 0 < 1/(1+C); positivity
  have hr1 : r ≤ 1 := by change 1/(1+C) ≤ 1; rw [div_le_one (by positivity)]; linarith
  have hrsmall : C*r^2 ≤ 1 := by
    have hrr : (1+C)*r = 1 := by change (1+C)*(1/(1+C))=1; field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hr1 hr.le,hrr,
      congrArg (fun t : ℝ => t*r) hrr, sq_nonneg r,hr1]
  have habound : a^(2*v+2) ≤ a^2 := by
    rw [show 2*v+2=2*(v+1) by omega,pow_mul,pow_succ]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sq_nonneg a) (by linarith) : (a^2)^v ≤ 1)
  let A := ((2*v+2:ℕ):ℝ)*a^(2*v+1)*r
  have hpt (x : ℝ) (hx : |x| ≤ 1) :
      (a+r*g x)^(2*v+2) ≤ a^(2*v+2)+A*g x+(C*r^2)*(g x)^2 := by
    have hgx := legendreSum_point_bound b hx
    change (g x)^2 ≤ 18225*m at hgx
    have hgabs : |g x| ≤ 135 := by nlinarith only [hgx,hn,sq_nonneg a,sq_abs (g x),abs_nonneg (g x)]
    have hb : |a+r*g x| ≤ 136 := by
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_pos hr]
      have := mul_le_mul hr1 hgabs (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      linarith
    have he := (abs_le.mp (bounded_power_remainder (2*v) a (a+r*g x)
      (M := 136) (by norm_num) (by linarith) hb)).2
    change _ ≤ C*(a+r*g x-a)^2 at he
    dsimp [A]
    linarith only [he]
  have hmajor := integral_mono_ae (integrable_continuous_unit_coordinate
      ((continuous_const.add (continuous_const.mul hg)).pow (2*v+2)))
    (integrable_continuous_unit_coordinate ((continuous_const.add (continuous_const.mul hg)).add
      (continuous_const.mul (hg.pow 2)))) (μ := fieldCoordinateLaw 1)
    (by filter_upwards [ae_cond_mem (μ:=volume) (s:=Icc (-1:ℝ) 1) measurableSet_Icc] with x hx
        exact hpt x (abs_le.mpr hx))
  change (∫ x, (a+r*g x)^(2*v+2) ∂fieldCoordinateLaw 1) ≤ _
  apply hmajor.trans
  rw [integral_add (integrable_continuous_unit_coordinate (continuous_const.add (continuous_const.mul hg)))
    (integrable_continuous_unit_coordinate (continuous_const.mul (hg.pow 2))),
    integral_add (integrable_const _) (integrable_continuous_unit_coordinate (continuous_const.mul hg)),
    integral_const,integral_const_mul,integral_const_mul]
  simp only [measureReal_univ_eq_one,one_smul]
  change a^(2*v+2)+A*(∫ x, g x ∂fieldCoordinateLaw 1)+(C*r^2)*m ≤ 1
  change (∫ x, g x ∂fieldCoordinateLaw 1)=0 at hc
  rw [hc,mul_zero,add_zero]
  linarith only [mul_le_mul_of_nonneg_right hrsmall hmn,hn,habound]

private theorem legendreSum_scale (c : ℝ) (b : Fin 5 → ℝ) (x : ℝ) :
    legendreSum (fun i => c*b i) x = c*legendreSum b x := by
  simp only [legendreSum,Finset.mul_sum,mul_assoc]

/-- The one-variable L² to L^(2v+2) contraction used in (NF.2), in moment
form. The damping factor is fixed by v alone. -/
theorem damped_coordinate_moment (v : ℕ) (a : ℝ) (b : Fin 5 → ℝ)
    (hc : (∫ x, legendreSum b x ∂fieldCoordinateLaw 1) = 0) :
    (∫ x, (a + coordinateDamping v * legendreSum b x)^(2*v+2) ∂fieldCoordinateLaw 1) ≤
      (a^2 + ∫ x, (legendreSum b x)^2 ∂fieldCoordinateLaw 1)^(v+1) := by
  let m := ∫ x, (legendreSum b x)^2 ∂fieldCoordinateLaw 1
  let total := a^2+m
  let c := Real.sqrt total
  have hm : 0 ≤ m := integral_nonneg (fun _ => sq_nonneg _)
  have ht : 0 ≤ total := add_nonneg (sq_nonneg _) hm
  have hcs : c^2=total := Real.sq_sqrt ht
  by_cases hzero : total=0
  · have ha : a=0 := by change a^2+m=0 at hzero; nlinarith only [hzero,hm,sq_nonneg a]
    have hm0 : m = 0 := by change a^2+m=0 at hzero; simpa [ha] using hzero
    have hpt : ∀ᵐ x ∂fieldCoordinateLaw 1, legendreSum b x=0 := by
      filter_upwards [ae_cond_mem (μ := (volume : Measure ℝ)) (s := Icc (-1:ℝ) 1) measurableSet_Icc] with x hx
      have hh := legendreSum_point_bound b (abs_le.mpr hx)
      change (legendreSum b x)^2 ≤ 18225*m at hh
      nlinarith only [hh,hm0,sq_nonneg (legendreSum b x)]
    have hi := integral_congr_ae (hpt.mono (fun x hx => show
      (a+coordinateDamping v * legendreSum b x)^(2*v+2) = 0 by simp [hx,ha]))
    rw [hi]
    change _ ≤ total^(v+1)
    simp [hzero]
  · have hcpos : 0 < c := Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm hzero))
    let B (i : Fin 5) := c⁻¹*b i
    have hB (x) : legendreSum B x = c⁻¹*legendreSum b x := legendreSum_scale .. 
    have hcB : (∫ x, legendreSum B x ∂fieldCoordinateLaw 1)=0 := by
      simp_rw [hB,integral_const_mul,hc,mul_zero]
    have hmB : (∫ x, (legendreSum B x)^2 ∂fieldCoordinateLaw 1)=c⁻¹^2*m := by
      simp_rw [hB,mul_pow,integral_const_mul,m]
    have hn : (c⁻¹*a)^2 + (∫ x, (legendreSum B x)^2 ∂fieldCoordinateLaw 1)=1 := by
      rw [hmB,mul_pow,← mul_add]
      change c⁻¹^2 * total=1
      rw [← hcs]
      field_simp
    have h := damped_coordinate_normalized v (c⁻¹*a) B hcB hn
    simp_rw [hB,show ∀ z : ℝ, c⁻¹*a+coordinateDamping v*(c⁻¹*z)=
      c⁻¹*(a+coordinateDamping v*z) by intro z; ring,mul_pow,integral_const_mul] at h
    have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hcpos.le (2*v+2))
    rw [← mul_assoc,← mul_pow, mul_inv_cancel₀ hcpos.ne',one_pow,one_mul,mul_one] at hh
    change _ ≤ total^(v+1)
    rw [← hcs,← pow_mul]
    simpa [Nat.mul_add] using hh

end
end RFHeisenberg
