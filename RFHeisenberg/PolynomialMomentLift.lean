import RFHeisenberg.ProductHypercontractivity
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Moment lifting for actual multivariate field polynomials of degree at most four -/

namespace RFHeisenberg
open Polynomial MeasureTheory ProductVariance
noncomputable section

def legendrePowerCoeff (a : ℕ) : Fin 5 → ℝ :=
  legendreCoefficients (fun j => if j.val=a then 1 else 0)

theorem legendre_power (a : ℕ) (ha : a ≤ 4) (x : ℝ) :
    legendreSum (legendrePowerCoeff a) x = x^a := by
  unfold legendreSum legendrePowerCoeff
  rw [← quartic_legendre_expansion]
  interval_cases a <;> norm_num [quarticCoordinate]

private theorem legendre_zero_coeff (j : Fin 5) (hj : j≠0) : legendrePowerCoeff 0 j = 0 := by
  fin_cases j <;> norm_num [legendrePowerCoeff,legendreCoefficients] at *

theorem tensorLegendre_sum {ι : Type*} (n : ℕ) (r : Fin 5 → ℝ) (s : Finset ι)
    (B : ι → (Fin n → Fin 5) → ℝ) (x : Fin n → ℝ) :
    tensorLegendre n r (fun j => ∑ e ∈ s, B e j) x = ∑ e ∈ s, tensorLegendre n r (B e) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tensorLegendre,legendreSum]
    simp_rw [ih (fun e k => B e (Fin.cons _ k))]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]

private theorem tensor_product_monomial (n : ℕ) (a : Fin n → ℕ) (ha : ∀ i, a i ≤ 4) (x : Fin n → ℝ) :
    tensorLegendre n (fun _ => 1) (fun j => ∏ i, legendrePowerCoeff (a i) (j i)) x =
      ∏ i, (x i)^(a i) := by
  induction n with
  | zero => simp [tensorLegendre]
  | succ n ih =>
    simp only [tensorLegendre,one_mul,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw [tensorLegendre_scale,ih (fun i => a i.succ) (fun i => ha i.succ)]
    unfold legendreSum
    rw [← legendre_power _ (ha 0) (x 0)]
    simp only [legendreSum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

def fieldLegendreTable {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (j : Fin n → Fin 5) : ℝ :=
  ∑ e ∈ P.support, P.coeff e * ∏ i, legendrePowerCoeff (e i) (j i)

private theorem exponent_total {n : ℕ} (e : Fin n →₀ ℕ) : (∑ i, e i) = e.sum (fun _ k => k) := by
  exact (e.sum_of_support_subset (Finset.subset_univ _) (fun _ k => k) (by simp)).symm

theorem field_legendre_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (hd : P.totalDegree ≤ 4)
    (x : Fin n → ℝ) : tensorLegendre n (fun _ => 1) (fieldLegendreTable P) x = MvPolynomial.eval x P := by
  unfold fieldLegendreTable
  rw [tensorLegendre_sum,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro e he
  rw [tensorLegendre_scale,tensor_product_monomial]
  intro i
  have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
  rw [exponent_total] at h
  exact h.trans ((MvPolynomial.le_totalDegree he).trans hd)

theorem field_legendre_order {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (j : Fin n → Fin 5)
    (hj : fieldLegendreTable P j ≠ 0) : modeCount j ≤ P.totalDegree := by
  obtain ⟨e, he, h⟩ : ∃ e ∈ P.support, P.coeff e * ∏ i, legendrePowerCoeff (e i) (j i) ≠ 0 := by
    by_contra! hh
    exact hj (Finset.sum_eq_zero hh)
  have hprod := (mul_ne_zero_iff.mp h).2
  have hi (i) (hne : j i≠0) : 0 < e i := by
    by_contra! hz
    have he0 := Nat.eq_zero_of_le_zero hz
    apply hprod
    exact Finset.prod_eq_zero (Finset.mem_univ i) (he0 ▸ legendre_zero_coeff _ hne)
  calc modeCount j = ∑ i ∈ Finset.univ.filter (fun i => j i≠0), 1 := by simp [modeCount]
       _ ≤ ∑ i ∈ Finset.univ.filter (fun i => j i≠0), e i :=
         Finset.sum_le_sum (fun i h => hi i (Finset.mem_filter.mp h).2)
       _ ≤ ∑ i, e i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
         (fun _ _ _ => Nat.zero_le _)
       _ ≤ P.totalDegree := (exponent_total e).le.trans (MvPolynomial.le_totalDegree he)

/-- The squared L² norm on the actual independent unit square coordinates
controls every even moment with a loss independent of their number. -/
theorem polynomial_even_moment {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (hd : P.totalDegree ≤ 4) (v : ℕ) :
    let ν := productLaw (fieldCoordinateLaw 1) n
    (∫ x, (MvPolynomial.eval x P)^(2*v+2) ∂ν) ≤
      ((coordinateDamping v)⁻¹^(2*P.totalDegree) * ∫ x, (MvPolynomial.eval x P)^2 ∂ν)^(v+1) := by
  have h := tensor_legendre_moment n P.totalDegree v (fieldLegendreTable P) (field_legendre_order P)
  simpa only [field_legendre_eval P hd] using h

end
end RFHeisenberg
