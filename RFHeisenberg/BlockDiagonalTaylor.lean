import RFHeisenberg.TorqueCoefficientBudget
import RFHeisenberg.RawTorqueAtAllAngles
import RFHeisenberg.BlockAngularParity
import RFHeisenberg.FullReadCorrection

/-! Site and edge Taylor expansion of the genuine diagonal microscopic energy
in the uncut fourth-order chart. The input coefficients may be unbounded. -/
namespace RFHeisenberg
noncomputable section
open Polynomial Real Set
open scoped Polynomial

def diagonalJet (u v w z : ℝ) : ℝ[X] :=
  jetPolynomial u v w + monomial 4 z

def diagonalFieldPolynomial (f a : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X*(C (-f) + C (-a)*p + C (f/2)*p^2 + C (a/6)*p^3)

def diagonalExchangePolynomial (p : ℝ[X]) : ℝ[X] :=
  C (1/2:ℝ)*p^2-C (1/24:ℝ)*p^4

def diagonalTaylor4 (P : ℝ[X]) (t : ℝ) := ∑ i∈Finset.range 5,P.coeff i*t^i

private theorem truncation_error (P : ℝ[X]) {t : ℝ} (ht : 0≤t) (ht₁ : t≤1) :
    |P.eval t-diagonalTaylor4 P t|≤t^5*polynomialAbsMass P := by
  let s := P.support.filter (fun i : ℕ => 5 ≤ i)
  have hlow : (∑ i ∈ P.support.filter (fun i : ℕ => ¬ 5 ≤ i), P.coeff i*t^i) =
      ∑ i ∈ Finset.range 5,P.coeff i*t^i := by
    apply Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2;omega))
    · intro i hi hn
      have hh : i∉P.support := fun hs => hn (Finset.mem_filter.mpr ⟨hs,by have := Finset.mem_range.mp hi;omega⟩)
      rw [Polynomial.notMem_support_iff.mp hh,zero_mul]

  have hparts := Finset.sum_filter_add_sum_filter_not P.support (fun i : ℕ => 5 ≤ i) (fun i => P.coeff i*t^i)
  have he : P.eval t-diagonalTaylor4 P t = ∑ i∈s, P.coeff i*t^i := by
    rw [diagonalTaylor4,←hlow,eval_eq_sum,Polynomial.sum,←hparts];ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i∈s,t^5*|P.coeff i| := Finset.sum_le_sum fun i hi => by
      rw [abs_mul,abs_of_nonneg (pow_nonneg ht _),mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht₁ (Finset.mem_filter.mp hi).2) (abs_nonneg _)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)) (pow_nonneg ht 5)

private theorem cos_quartic_error (x : ℝ) : |cos x-(1-x^2/2+x^4/24)|≤3*|x|^6 := by
  let F z := cos z-(1-z^2/2+z^4/24)
  have hD z : HasDerivAt F (-(sin z-(z-z^3/6))) z := by
    convert (hasDerivAt_cos z).sub ((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id z).pow 2).div_const 2))).add
      (((hasDerivAt_id z).pow 4).div_const 24)) using 1 <;> dsimp [F] <;> ring
  have H := (convex_uIcc (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (f:=F) (fun z _ => (hD z).differentiableAt) (C:=3*|x|^5)
    (fun z hz => by
      rw [(hD z).deriv,Real.norm_eq_abs,abs_neg]
      apply (sin_cubic_error z).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by simpa using abs_sub_left_of_mem_uIcc hz) 5) (by norm_num))
    (x:=0) (y:=x) left_mem_uIcc right_mem_uIcc
  simpa [F,Real.norm_eq_abs,pow_succ |x| 5,mul_assoc] using H

private theorem diagonalJet_eval (u v w z t : ℝ) :
    (diagonalJet u v w z).eval t=quarticAngleValue t u v w z := by
  simp [diagonalJet,jetPolynomial,quarticAngleValue,eval_monomial];ring

theorem diagonalExchange_error (u v w z : ℝ) {t : ℝ} (ht : 0≤t) (ht₁ : t≤1) :
    let p := diagonalJet u v w z
    let K := localJetSize u v w z
    |(1-cos (quarticAngleValue t u v w z))-diagonalTaylor4 (diagonalExchangePolynomial p) t|≤
      t^5*(3*K^6+polynomialAbsMass (diagonalExchangePolynomial p)) := by
  intro p K
  let a := quarticAngleValue t u v w z
  have h₀ : 0≤K := by dsimp [K,localJetSize];positivity
  have ha : |a|≤t*K := scaledQuartic_bound ht ht₁ ..
  have hs := pow_le_pow_left₀ (abs_nonneg a) ha 6
  rw [mul_pow] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht₁ (by decide : 5≤6)) (pow_nonneg h₀ 6))
  have he : (diagonalExchangePolynomial p).eval t=a^2/2-a^4/24 := by
    simp [diagonalExchangePolynomial,p,diagonalJet_eval,a];ring
  apply (abs_sub_le _ ((diagonalExchangePolynomial p).eval t) _).trans
  rw [mul_add]
  apply add_le_add _ (truncation_error _ ht ht₁)
  rw [he,show 1-cos a-(a^2/2-a^4/24)= -(cos a-(1-a^2/2+a^4/24)) by ring,abs_neg]
  nlinarith only [cos_quartic_error a,h]

theorem diagonalField_error (f a u v w z : ℝ) {t : ℝ} (ht : 0≤t) (ht₁ : t≤1) :
    let p := diagonalJet u v w z
    let K := localJetSize u v w z
    let q := quarticAngleValue t u v w z
    |(-t)*(f*cos q+a*sin q)-diagonalTaylor4 (diagonalFieldPolynomial f a p) t|≤
      t^5*(3*|f| *K^4+3*|a| *K^5+polynomialAbsMass (diagonalFieldPolynomial f a p)) := by
  intro p K q
  have h₀ : 0≤K := by dsimp [K,localJetSize];positivity
  have hq : |q|≤t*K := scaledQuartic_bound ht ht₁ ..
  have h₄ := pow_le_pow_left₀ (abs_nonneg q) hq 4
  have h₅ := pow_le_pow_left₀ (abs_nonneg q) hq 5
  rw [mul_pow] at h₄ h₅
  have h₆ : t^6≤t^5 := pow_le_pow_of_le_one ht ht₁ (by decide)
  have he : (diagonalFieldPolynomial f a p).eval t =
      t*(-f-a*q+(f/2)*q^2+(a/6)*q^3) := by
    simp only [diagonalFieldPolynomial,eval_mul,eval_X,eval_add,eval_C,eval_pow,p,diagonalJet_eval,q]
    ring
  apply (abs_sub_le _ ((diagonalFieldPolynomial f a p).eval t) _).trans
  rw [mul_add (t^5)]
  apply add_le_add _ (truncation_error _ ht ht₁)
  rw [he,show -t*(f*cos q+a*sin q)-t*(-f-a*q+f/2*q^2+a/6*q^3)=
    (-t*f)*(cos q-(1-q^2/2))+(-t*a)*(sin q-(q-q^3/6)) by ring]
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_neg,abs_of_nonneg ht]
  have hc := mul_le_mul_of_nonneg_left (cos_quadratic_error q) (mul_nonneg ht (abs_nonneg f))
  have hs := mul_le_mul_of_nonneg_left (sin_cubic_error q) (mul_nonneg ht (abs_nonneg a))
  nlinarith only [hc,hs,mul_le_mul_of_nonneg_left h₄ (mul_nonneg ht (abs_nonneg f)),
    mul_le_mul_of_nonneg_left h₅ (mul_nonneg ht (abs_nonneg a)),
    mul_le_mul_of_nonneg_right h₆ (mul_nonneg (abs_nonneg a) (pow_nonneg h₀ 5))]

private theorem diagonal_product_coeff (k : ℕ) (A B : ℝ[X]) :
    (A*B).coeff k=∑ i ∈ Finset.range (k+1), A.coeff i * B.coeff (k-i) :=
  (coeff_mul A B k).trans (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i * B.coeff j) k)

private theorem diagonal_power_coefficients (u v w z : ℝ) :
    let p := diagonalJet u v w z
    ∀ k ∈ Finset.range 5,
      (p^2).coeff k=([0,0,u^2,2*u*v,v^2+2*u*w] : List ℝ)[k]! ∧
      (p^3).coeff k=([0,0,0,u^3,3*u^2*v] : List ℝ)[k]! ∧
      (p^4).coeff k=([0,0,0,0,u^4] : List ℝ)[k]! := by
  intro p k hk
  have hk' := Finset.mem_range.mp hk
  interval_cases k <;>
    norm_num [p,diagonalJet,jetPolynomial,pow_succ,diagonal_product_coeff,Finset.sum_range_succ,
      coeff_monomial,coeff_one] <;> ring_nf <;> simp

theorem diagonalTaylor4_exchange_explicit (u v w z t : ℝ) :
    diagonalTaylor4 (diagonalExchangePolynomial (diagonalJet u v w z)) t =
      t^2*(u^2/2) + t^3*(u*v) + t^4*(v^2/2+u*w-u^4/24) := by
  have h := diagonal_power_coefficients u v w z
  simp only [diagonalTaylor4,Finset.sum_range_succ,Finset.sum_range_zero,diagonalExchangePolynomial,
    coeff_sub,coeff_C_mul]
  norm_num [ (h 0 (by decide)).1, (h 1 (by decide)).1, (h 2 (by decide)).1, (h 3 (by decide)).1,
    (h 4 (by decide)).1, (h 0 (by decide)).2.2, (h 1 (by decide)).2.2, (h 2 (by decide)).2.2,
    (h 3 (by decide)).2.2, (h 4 (by decide)).2.2]
  ring

theorem diagonalTaylor4_field_explicit (f a u v w z t : ℝ) :
    diagonalTaylor4 (diagonalFieldPolynomial f a (diagonalJet u v w z)) t =
      -t*f - t^2*(a*u) + t^3*(f*u^2/2-a*v) + t^4*(f*u*v+a*u^3/6-a*w) := by
  have h := diagonal_power_coefficients u v w z
  simp only [diagonalTaylor4,Finset.sum_range_succ,Finset.sum_range_zero,diagonalFieldPolynomial,
    coeff_X_mul,coeff_X_mul_zero,coeff_add,coeff_C_mul]
  simp only [(h 0 (by decide)).1, (h 1 (by decide)).1, (h 2 (by decide)).1, (h 3 (by decide)).1,
    (h 0 (by decide)).2.1, (h 1 (by decide)).2.1, (h 2 (by decide)).2.1, (h 3 (by decide)).2.1]
  norm_num [diagonalJet,jetPolynomial,coeff_monomial,coeff_C]
  ring

theorem localAngleCorrection_eq_readJet {d N : ℕ} (hd : 5 ≤ d) (μ t : ℝ) (r : ℕ)
    (x : Site d N) (g : Field d N) (s : ℝ) :
    localAngleCorrection μ t r x g s =
      quarticAngleValue t (blockReadJet 1 μ r g s x) (blockReadJet 2 μ r g s x)
        (blockReadJet 3 μ r g s x) (blockReadJet 4 μ r g s x) := by
  have h := raw_minus_localAngle_eq hd μ t r x g s
  simp only [Fin.sum_univ_four, higherReadError] at h
  norm_num [rawAngleCorrection,quarticAngleAt,quarticAngleValue,physicalResponseOfOrder] at h
  norm_num [quarticAngleValue,blockReadJet,physicalResponseOfOrder]
  linarith only [h]

end
end RFHeisenberg
