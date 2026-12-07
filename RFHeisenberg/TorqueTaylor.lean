import RFHeisenberg.TorquePolynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Scalar Taylor remainders in the fourth-order angular equation

These estimates hold for unbounded coefficient inputs, before taking any
moment or applying the sitewise cutoff. They retain the fifth power in
the exchange and mass torque and the outer field factor in the site term.
-/

namespace RFHeisenberg
open Set Polynomial
noncomputable section

theorem cos_quadratic_error (x : ℝ) :
    |Real.cos x-(1-x^2/2)| ≤ 3*|x|^4 := by
  by_cases hx : |x| ≤ 1
  · exact (Real.cos_bound hx).trans (by nlinarith only [pow_nonneg (abs_nonneg x) 4])
  · have h₁ : 1 ≤ |x| := le_of_not_ge hx
    have h₂ : 1 ≤ |x|^2 := by simpa using (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h₁ 2)
    have h₄ : |x|^2 ≤ |x|^4 := by nlinarith only [sq_nonneg (|x|^2-1),h₂]
    have h₄' := sq_abs x
    rw [abs_le]
    constructor <;> linarith only [Real.neg_one_le_cos x, Real.cos_le_one x,h₂,h₄,h₄']

theorem sin_cubic_error (x : ℝ) : |Real.sin x-(x-x^3/6)| ≤ 3*|x|^5 := by
  let f (z : ℝ) := Real.sin z-(z-z^3/6)
  have hd (z) : HasDerivAt f (Real.cos z-(1-z^2/2)) z := by
    convert (Real.hasDerivAt_sin z).sub
      ((hasDerivAt_id z).sub (((hasDerivAt_id z).pow 3).div_const 6)) using 1
    dsimp
    ring
  have h := (convex_uIcc (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun z _ => (hd z).differentiableAt) (C := 3*|x|^4)
    (fun z hz => by
      rw [(hd z).deriv,Real.norm_eq_abs]
      apply (cos_quadratic_error z).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using abs_sub_left_of_mem_uIcc hz) _)
    (x := 0) (y := x) left_mem_uIcc right_mem_uIcc
  simpa [f,Real.norm_eq_abs,pow_succ x 4,pow_succ |x| 4,mul_assoc] using h

def cubicJetValue (t u v w : ℝ) : ℝ := t*u+t^2*v+t^3*w

private theorem eval_jet (t u v w : ℝ) :
    (jetPolynomial u v w).eval t = cubicJetValue t u v w := by
  simp [jetPolynomial,cubicJetValue,Polynomial.eval_monomial]
  ring

theorem sineJet_numeric_error (t u v w : ℝ) :
    |Real.sin (cubicJetValue t u v w) - (sineJet u v w).eval t| ≤
      3 * |cubicJetValue t u v w|^5 := by
  simpa only [sineJet,eval_sub,eval_mul,eval_C,eval_pow,eval_jet,one_div,
    div_eq_inv_mul,mul_one] using sin_cubic_error (cubicJetValue t u v w)

theorem sourceJet_numeric_error (t f a u v w : ℝ) :
    let h := cubicJetValue t u v w
    |t*(a*Real.cos h-f*Real.sin h)-(sourceJet f a u v w).eval t| ≤
      |t| *(3*|a| *|h|^4+3*|f| *|h|^5) := by
  dsimp only
  let h := cubicJetValue t u v w
  have he : (sourceJet f a u v w).eval t = t*(a*(1-h^2/2)-f*(h-h^3/6)) := by
    simp only [sourceJet,eval_jet,Polynomial.eval_monomial,eval_mul,eval_sub,eval_add,
      eval_pow,eval_C,one_mul,pow_one,h]
    ring
  rw [he]
  change |t*(a*Real.cos h-f*Real.sin h)-t*(a*(1-h^2/2)-f*(h-h^3/6))| ≤ _
  rw [show t*(a*Real.cos h-f*Real.sin h)-t*(a*(1-h^2/2)-f*(h-h^3/6)) =
    t*(a*(Real.cos h-(1-h^2/2))-f*(Real.sin h-(h-h^3/6))) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  calc _ ≤ |a| *(3*|h|^4)+|f| *(3*|h|^5) :=
         add_le_add (mul_le_mul_of_nonneg_left (cos_quadratic_error h) (abs_nonneg _))
           (mul_le_mul_of_nonneg_left (sin_cubic_error h) (abs_nonneg _))
       _ = _ := by ring

end
end RFHeisenberg
