import RFHeisenberg.AngularPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Coercivity of an actual transformed bond (Z.1)

The two endpoint changes may differ, and either one may be the identity
at a pinned site. The residual after subtracting the diagonal primitive
is compared to the clean cosine bond on both orientations of the interval.
-/

namespace RFHeisenberg
open Set MeasureTheory
noncomputable section

def transformedBond (T S : ℝ → ℝ) (v u : ℝ) : ℝ := 1-Real.cos (T v-S u)
def bondPrimitive (T S T' : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∫ s in u..v, T' s*Real.sin (T s-S s)
def bondRemainder (T S T' : ℝ → ℝ) (v u : ℝ) : ℝ :=
  transformedBond T S v u - transformedBond T S u u - bondPrimitive T S T' u v

private theorem abs_cos_change (a b : ℝ) : |Real.cos a-Real.cos b| ≤ |a-b| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := Real.cos) (fun z _ => (Real.hasDerivAt_cos z).differentiableAt) (C := 1)
    (fun z _ => by simpa [(Real.hasDerivAt_cos z).deriv] using Real.abs_sin_le_one z)
    (x := b) (y := a) (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using h

private theorem product_cos_error (c b A B : ℝ) {δ : ℝ} (hd : δ ≤ 1)
    (hc : |c-1| ≤ δ) (hb : |b-1| ≤ δ) (hab : |A-B| ≤ 2*δ) :
    |c*b*Real.cos A-Real.cos B| ≤ 5*δ := by
  have hc' : |c| ≤ 2 := by
    calc |c| = |(c-1)+1| := by ring_nf
         _ ≤ |c-1|+|1| := abs_add_le .. 
         _ ≤ 2 := by rw [abs_one]; linarith
  have hp : |c*b-1| ≤ 3*δ := by
    rw [show c*b-1 = c*(b-1)+(c-1) by ring]
    calc _ ≤ |c*(b-1)|+|c-1| := abs_add_le ..
         _ ≤ 2*δ+δ := by
           rw [abs_mul]
           exact add_le_add (mul_le_mul hc' hb (abs_nonneg _) (by norm_num)) hc
         _ = _ := by ring
  rw [show c*b*Real.cos A-Real.cos B =
    (c*b-1)*Real.cos A+(Real.cos A-Real.cos B) by ring]
  calc _ ≤ |(c*b-1)*Real.cos A|+|Real.cos A-Real.cos B| := abs_add_le ..
       _ ≤ 3*δ*1+2*δ := by
         rw [abs_mul]
         exact add_le_add (mul_le_mul hp (Real.abs_cos_le_one _) (abs_nonneg _)
           (by linarith only [abs_nonneg (c-1),hc])) ((abs_cos_change A B).trans hab)
       _ = _ := by ring

theorem transformed_bond_error (T S T' S' : ℝ → ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    (hT : ∀ z, HasDerivAt T (T' z) z) (hS : ∀ z, HasDerivAt S (S' z) z)
    (htc : Continuous T') (ht : ∀ z, |T z-z| ≤ δ) (hs : ∀ z, |S z-z| ≤ δ)
    (ht' : ∀ z, |T' z-1| ≤ δ) (hs' : ∀ z, |S' z-1| ≤ δ) (v u : ℝ) :
    |bondRemainder T S T' v u - (1-Real.cos (v-u))| ≤ 5*δ*(v-u)^2 := by
  let H (s z : ℝ) := T' s*(Real.sin (T s-S z)-Real.sin (T s-S s))-Real.sin (s-z)
  have hdiff (s z) : HasDerivAt (H s)
      (-(T' s*S' z*Real.cos (T s-S z)) + Real.cos (s-z)) z := by
    have h1 := (Real.hasDerivAt_sin _).comp z ((hS z).const_sub (T s))
    have h2 := (Real.hasDerivAt_sin _).comp z ((hasDerivAt_id z).const_sub s)
    convert (((h1.sub_const _).const_mul (T' s)).sub h2) using 1
    dsimp [Function.comp_def,H]
    ring
  have hpt (s z) : |H s z| ≤ 5*δ*|z-s| := by
    have hder (k) : ‖deriv (H s) k‖ ≤ 5*δ := by
      rw [(hdiff s k).deriv,Real.norm_eq_abs,neg_add_eq_sub,abs_sub_comm]
      apply product_cos_error _ _ _ _ hδ (ht' s) (hs' k)
      rw [show T s-S k-(s-k)=(T s-s)-(S k-k) by ring]
      exact (abs_sub _ _).trans (by linarith only [ht s,hs k])
    have hr := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := H s) (fun k _ => (hdiff s k).differentiableAt)
      (fun k _ => hder k) (x := s) (y := z) (mem_univ _) (mem_univ _)
    simpa only [H,sub_self,mul_zero,Real.sin_zero,sub_zero,Real.norm_eq_abs] using hr
  have tc : Continuous T := continuous_iff_continuousAt.mpr (fun z => (hT z).continuousAt)
  have sc : Continuous S := continuous_iff_continuousAt.mpr (fun z => (hS z).continuousAt)
  have h1 (s) : HasDerivAt (fun k => transformedBond T S k u)
      (T' s*Real.sin (T s-S u)) s := by
    have hh := ((Real.hasDerivAt_cos _).comp s ((hT s).sub_const (S u))).const_sub 1
    convert hh using 1
    dsimp
    ring
  have h2 (s) : HasDerivAt (fun k : ℝ => 1-Real.cos (k-u)) (Real.sin (s-u)) s := by
    convert (((Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).sub_const u)).const_sub 1) using 1
    dsimp
    ring
  have I₁ : Continuous (fun s => T' s * Real.sin (T s - S u)) := by fun_prop
  have I₂ : Continuous (fun s => T' s * Real.sin (T s - S s)) := by fun_prop
  have I₃ : Continuous (fun s : ℝ => Real.sin (s-u)) := by fun_prop
  have E₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (fun s _ => h1 s) (I₁.intervalIntegrable _ _)
  have E₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
    (fun s _ => h2 s) (I₃.intervalIntegrable _ _)
  have heq : bondRemainder T S T' v u-(1-Real.cos (v-u)) = ∫ s in u..v, H s u := by
    simp only [sub_self,Real.cos_zero,sub_zero] at E₂
    unfold bondRemainder bondPrimitive
    rw [← E₁,← E₂]
    simp only [H,mul_sub]
    rw [intervalIntegral.integral_sub ((I₁.sub I₂).intervalIntegrable _ _) (I₃.intervalIntegrable _ _),
      intervalIntegral.integral_sub (I₁.intervalIntegrable _ _) (I₂.intervalIntegrable _ _)]
  rw [heq,← Real.norm_eq_abs]
  have h0 : 0 ≤ 5*δ := by linarith only [abs_nonneg (T u-u),ht u]
  calc _ ≤ (5*δ*|v-u|)*|v-u| := by
         apply intervalIntegral.norm_integral_le_of_norm_le_const
         intro s h
         rw [Real.norm_eq_abs]
         apply (hpt s u).trans
         rw [abs_sub_comm u]
         exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc h)) h0
       _ = _ := by rw [mul_assoc,← pow_two,sq_abs]

/-- The shortest bond angle has absolute value at most pi. In that interval
the remainder is coercive for every pair of admissible endpoint changes. -/
theorem transformed_bond_coercive (T S T' S' : ℝ → ℝ) {δ : ℝ} (hδ : δ ≤ 1)
    (hsmall : 5*δ ≤ 1/Real.pi^2)
    (hT : ∀ z, HasDerivAt T (T' z) z) (hS : ∀ z, HasDerivAt S (S' z) z)
    (htc : Continuous T') (ht : ∀ z, |T z-z| ≤ δ) (hs : ∀ z, |S z-z| ≤ δ)
    (ht' : ∀ z, |T' z-1| ≤ δ) (hs' : ∀ z, |S' z-1| ≤ δ) (v u : ℝ)
    (hvu : |v-u| ≤ Real.pi) :
    (v-u)^2/Real.pi^2 ≤ bondRemainder T S T' v u ∧
      bondRemainder T S T' v u ≤ (1/2+5*δ)*(v-u)^2 := by
  have h := abs_le.mp (transformed_bond_error T S T' S' hδ hT hS htc ht hs ht' hs' v u)
  have hl := Real.cos_le_one_sub_mul_cos_sq hvu
  have hu := Real.one_sub_sq_div_two_le_cos (x := v-u)
  have he := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (v-u))
  constructor
  · rw [show (v-u)^2/Real.pi^2 = (1/Real.pi^2)*(v-u)^2 by ring]
    rw [show (2:ℝ)/Real.pi^2 = 2*(1/Real.pi^2) by ring] at hl
    linarith only [h.1,hl,he]
  · linarith only [h.2,hu]

end
end RFHeisenberg
