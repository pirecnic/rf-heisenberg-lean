import RFHeisenberg.UniformCoordinatePoincare
import RFHeisenberg.ProductVariance
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Freezing every field coordinate except one

For a physical polynomial this constructs its one-dimensional slice
explicitly. Its variance is bounded by the integral of the squared actual
coordinate derivative, with no dependence on the frozen input values.
-/

namespace RFHeisenberg
open MeasureTheory ProbabilityTheory Polynomial ProductVariance Set
open scoped Polynomial
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinateSlice (P : MvPolynomial ι ℝ) (i : ι) (x : ι → ℝ) : ℝ[X] :=
  ∑ e ∈ P.support, C (P.coeff e * ∏ j ∈ Finset.univ.erase i, (x j)^(e j)) * X^(e i)

theorem coordinateSlice_eval (P : MvPolynomial ι ℝ) (i : ι) (x : ι → ℝ) (a : ℝ) :
    (coordinateSlice P i x).eval a = MvPolynomial.eval (Function.update x i a) P := by
  classical
  simp only [coordinateSlice,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.prod_erase_mul (Finset.univ : Finset ι)
    (fun j => (Function.update x i a j)^(e j)) (Finset.mem_univ i),Function.update_self,mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem coordinateSlice_degree (P : MvPolynomial ι ℝ) (i : ι) (x : ι → ℝ)
    (hd : ∀ e ∈ P.support, e i ≤ 4) : (coordinateSlice P i x).natDegree ≤ 4 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  by_cases hz : P.coeff e * ∏ j ∈ Finset.univ.erase i, (x j)^(e j) = 0
  · rw [hz,C_0,zero_mul,natDegree_zero]
    omega
  · rw [natDegree_C_mul hz,natDegree_X_pow]
    exact hd e he

theorem coordinateSlice_variance (P : MvPolynomial ι ℝ) (i : ι) (x : ι → ℝ)
    (hd : ∀ e ∈ P.support, e i ≤ 4) :
    coordinateMoment (fieldCoordinateLaw 1) (fun z => MvPolynomial.eval z P) i x ≤
      ∫ a : ℝ, (deriv (fun r => MvPolynomial.eval (Function.update x i r) P) a)^2
        ∂fieldCoordinateLaw 1 := by
  let Q := coordinateSlice P i x
  have hfun : (fun r => MvPolynomial.eval (Function.update x i r) P) = fun r => Q.eval r :=
    funext (fun r => (coordinateSlice_eval P i x r).symm)
  unfold coordinateMoment centeredMoment
  rw [hfun]
  simpa only [funext (fun r => (Q.hasDerivAt r).deriv)] using unit_coordinate_poincare Q (coordinateSlice_degree P i x hd)

omit [DecidableEq ι] in
private theorem section_integrable (f : (ι → ℝ) × ℝ → ℝ) (hf : Continuous f) :
    let μ := fieldCoordinateLaw 1
    let ν := Measure.pi (fun _ : ι => μ)
    Integrable (fun x => ∫ a, f (x,a) ∂μ) ν := by
  let μ := fieldCoordinateLaw 1
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_fieldCoordinateLaw (by norm_num)
  let ν := Measure.pi (fun _ : ι => μ)
  let K := Icc (fun _ : ι => (-1:ℝ)) (fun _ => 1)
  let I := Icc (-1:ℝ) 1
  have hμ : ∀ᵐ a ∂μ, a ∈ I := ae_cond_mem measurableSet_Icc
  have hν : ∀ᵐ x ∂ν, ∀ i, x i ∈ I := ae_all_iff.mpr (fun i =>
    (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hμ)
  have hK : IsCompact (Set.prod K I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := (hK.image hf.norm).bddAbove
  apply Integrable.of_bound hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B
  filter_upwards [hν] with x hx
  have hb : ∀ᵐ a ∂μ, ‖f (x,a)‖ ≤ B := by
    filter_upwards [hμ] with a ha
    exact hB (Set.mem_image_of_mem _ (show (x,a) ∈ Set.prod K I from
      ⟨⟨fun i => (hx i).1,fun i => (hx i).2⟩,ha⟩))
  simpa using norm_integral_le_of_norm_le_const hb

/-- Coordinate energy estimate over a product cube. The indices can be just
the exterior coordinates and the coefficients can contain any frozen data. -/
theorem polynomial_product_variance (P : MvPolynomial ι ℝ)
    (hd : ∀ e ∈ P.support, ∀ i, e i ≤ 4) :
    let μ := fieldCoordinateLaw 1
    let ν := Measure.pi (fun _ : ι => μ)
    (∫ x, (MvPolynomial.eval x P-∫ y, MvPolynomial.eval y P ∂ν)^2 ∂ν) ≤
      ∑ i, ∫ x, ∫ a, (deriv (fun r => MvPolynomial.eval (Function.update x i r) P) a)^2 ∂μ ∂ν := by
  classical
  let μ := fieldCoordinateLaw 1
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_fieldCoordinateLaw (by norm_num)
  let ν := Measure.pi (fun _ : ι => μ)
  let F (x : ι → ℝ) := MvPolynomial.eval x P
  have hF : Continuous F := by
    simp only [F,MvPolynomial.eval_eq']
    fun_prop
  have hbase := exterior_square_error (ι:=ι) (by norm_num : (0:ℝ)<1)
    (fun _ : Unit => F) (fun _ => hF) ()
  apply hbase.trans
  apply Finset.sum_le_sum
  intro i _
  let q (x : ι → ℝ) (a : ℝ) := deriv (fun r => MvPolynomial.eval (Function.update x i r) P) a
  have hrepr (x a) : q x a = ((coordinateSlice P i x).derivative).eval a := by
    change deriv (fun r => MvPolynomial.eval (Function.update x i r) P) a = _
    simp_rw [← coordinateSlice_eval P i x]
    exact ((coordinateSlice P i x).hasDerivAt a).deriv
  have hq : Continuous (fun z : (ι → ℝ) × ℝ => (q z.1 z.2)^2) := by
    simp_rw [hrepr]
    simp only [coordinateSlice,derivative_sum,derivative_C_mul,derivative_X_pow,
      eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
    fun_prop
  apply integral_mono_of_nonneg _ (section_integrable _ hq)
  · exact Filter.Eventually.of_forall (fun x => coordinateSlice_variance P i x (fun e he => hd e he i))
  · apply Filter.Eventually.of_forall
    intro x
    let g (a : ℝ) := F (Function.update x i a)
    have hcont : Continuous g := hF.comp (continuous_const.update i continuous_id)
    have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
      (integrable_continuous_unit_coordinate (hcont.pow 2))
    have he := ProbabilityTheory.variance_eq_sub hg
    change 0 ≤ (∫ a, (g a)^2 ∂μ) - (∫ a, g a ∂μ)^2
    exact he ▸ ProbabilityTheory.variance_nonneg g μ

end
end RFHeisenberg
