import RFHeisenberg.FieldPolynomialSlices
import RFHeisenberg.SquarePolynomialMoments
import RFHeisenberg.CurrentSensitivity
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Coordinate Poincaré for the very same physical field sample

Replacing one flat coordinate by a fresh independent uniform variable
preserves its product law. The inner derivative in the slice inequality
is thus integrated exactly at the physical field.
-/
namespace RFHeisenberg
open MeasureTheory MvPolynomial ProductVariance
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem polynomial_coordinate_hasDerivAt (P : MvPolynomial ι ℝ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun r => eval (Function.update x i r) P) (eval (Function.update x i t) (pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add P Q h k => simpa only [map_add] using h.add k
  | mul_X P j h =>
    by_cases hj : j=i
    · subst j
      simpa only [pderiv_mul,map_add,map_mul,eval_X,pderiv_X_self,map_one,mul_one,Function.update_self,
        id_eq] using h.mul (hasDerivAt_id t)
    · simpa only [pderiv_mul,map_add,map_mul,eval_X,pderiv_X_of_ne hj,map_zero,mul_zero,add_zero,
        Function.update_of_ne hj] using h.mul_const (x j)

omit [DecidableEq ι] in
theorem integrable_finite_coordinate_cube {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi (fun _ : ι => fieldCoordinateLaw 1)) := by
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : (0:ℝ)<1)
  have hi : ∀ᵐ x ∂fieldCoordinateLaw 1, x ∈ Set.Icc (-1:ℝ) 1 :=
    ProbabilityTheory.ae_cond_mem measurableSet_Icc
  have hK := ae_all_iff.mpr (fun i : ι =>
    (measurePreserving_eval (fun _ : ι => fieldCoordinateLaw 1) i).quasiMeasurePreserving.ae hi)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=fun _ : ι => (-1:ℝ)) (b:=fun _ => 1)).image hf.norm).bddAbove
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [hK] with x hx
  exact hC (Set.mem_image_of_mem _ (show x ∈ Set.Icc (fun _ : ι => (-1:ℝ)) (fun _ => 1) from
    ⟨fun i => (hx i).1, fun i => (hx i).2⟩))

theorem flat_refresh_polynomial_square (Q : MvPolynomial ι ℝ) (i : ι) :
    let μ := fieldCoordinateLaw 1
    let ν := Measure.pi (fun _ : ι => μ)
    (∫ x, ∫ a, (eval (Function.update x i a) Q)^2 ∂μ ∂ν) =
      ∫ x, (eval x Q)^2 ∂ν := by
  let μ := fieldCoordinateLaw 1
  let ν := Measure.pi (fun _ : ι => μ)
  letI := isProbabilityMeasure_fieldCoordinateLaw (by norm_num : 0<(1:ℝ))
  let m (e : ι →₀ ℕ) (x : ι → ℝ) := ∏ j ∈ Finset.univ.erase i, (x j)^(e j)
  have hprod (e : ι →₀ ℕ) (x : ι → ℝ) (a : ℝ) :
      (∏ j, (Function.update x i a j)^(e j))=m e x*a^(e i) := by
    rw [← Finset.prod_erase_mul (Finset.univ : Finset ι) _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hm (e : ι →₀ ℕ) : (∫ x, m e x ∂ν) =
      ∏ j ∈ Finset.univ.erase i, ∫ a : ℝ, a^(e j) ∂μ := by
    let f (j : ι) (a : ℝ) := if j=i then 1 else a^(e j)
    have hh (x : ι → ℝ) : m e x=∏ j, f j (x j) := by
      rw [← Finset.prod_erase_mul (Finset.univ : Finset ι) _ (Finset.mem_univ i)]
      simp only [f,if_pos rfl,mul_one,m]
      apply Finset.prod_congr rfl;intro j hj;rw [if_neg (Finset.mem_erase.mp hj).1]
    simp_rw [hh]
    rw [integral_fintype_prod_eq_prod f,← Finset.prod_erase_mul (Finset.univ : Finset ι) _ (Finset.mem_univ i)]
    simp only [f,if_pos rfl,integral_const,measureReal_univ_eq_one,one_smul,mul_one]
    apply Finset.prod_congr rfl;intro j hj;simp only [if_neg (Finset.mem_erase.mp hj).1]
  let T := Q^2
  dsimp only
  change (∫ x, ∫ a, (eval (Function.update x i a) Q)^2 ∂μ ∂ν) = _
  simp_rw [← map_pow,show Q^2=T by rfl,eval_eq']
  simp_rw [hprod]
  have inner (x : ι → ℝ) :
      (∫ a, ∑ e ∈ T.support, T.coeff e*(m e x * a^(e i)) ∂μ) =
        ∑ e ∈ T.support, T.coeff e*m e x*(∫ a : ℝ, a^(e i) ∂μ) := by
    simp only [← mul_assoc]
    rw [integral_finset_sum _ (fun e _ => integrable_continuous_unit_coordinate (by fun_prop))]
    simp only [integral_const_mul, μ]
  simp_rw [inner]
  have hi (e : ι →₀ ℕ) : Continuous (m e) := by dsimp [m];fun_prop
  dsimp only [ν,μ]
  rw [integral_finset_sum _ (fun e _ => integrable_finite_coordinate_cube (by fun_prop)),
    integral_finset_sum _ (fun e _ => integrable_finite_coordinate_cube (by fun_prop))]
  apply Finset.sum_congr rfl;intro e _
  rw [integral_mul_const,integral_const_mul,integral_const_mul,hm,integral_fintype_prod_eq_prod (fun j (a:ℝ) => a^e j),
    ← Finset.prod_erase_mul (Finset.univ : Finset ι) (fun j => ∫ a : ℝ, a ^ e j ∂μ) (Finset.mem_univ i)]
  ring

theorem flat_polynomial_variance (P : MvPolynomial ι ℝ) (hd : P.totalDegree≤4) :
    let ν := Measure.pi (fun _ : ι => fieldCoordinateLaw 1)
    (∫ x, (eval x P-∫ y, eval y P ∂ν)^2 ∂ν) ≤
      ∑ i, ∫ x, (eval x (pderiv i P))^2 ∂ν := by
  have hs (e) (he : e ∈ P.support) (i : ι) : e i≤4 := by
    have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    have he' : (∑ j, e j)=e.sum (fun _ k => k) :=
      (e.sum_of_support_subset (Finset.subset_univ _) (fun _ k => k) (by simp)).symm
    rw [he'] at h
    exact h.trans ((le_totalDegree he).trans hd)
  have h := polynomial_product_variance P hs
  dsimp only at h ⊢
  simp_rw [(polynomial_coordinate_hasDerivAt ..).deriv] at h
  simpa only [flat_refresh_polynomial_square] using h

end
end RFHeisenberg
