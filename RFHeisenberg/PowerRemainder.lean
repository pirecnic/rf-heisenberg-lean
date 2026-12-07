import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # A real-power remainder used in the one-coordinate moment contraction -/

namespace RFHeisenberg
open Set
noncomputable section

theorem second_remainder_on_interval (f g : ℝ → ℝ) (a b K : ℝ)
    (hK : 0 ≤ K) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, DifferentiableAt ℝ g t)
    (hbound : ∀ t ∈ uIcc a b, |deriv g t| ≤ K) :
    |f b-f a-g a*(b-a)| ≤ K*(b-a)^2 := by
  let u := uIcc a b
  have hl (t : ℝ) (ht : t ∈ u) : |g t-g a| ≤ K*|t-a| := by
    simpa only [Real.norm_eq_abs] using (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
      (f:=g) (fun z _ => hg z) (fun z hz => (Real.norm_eq_abs _ ▸ hbound z hz))
      (x:=a) (y:=t) left_mem_uIcc ht
  let F (t : ℝ) := f t-g a*(t-a)
  have hd (t) : HasDerivAt F (g t-g a) t := by
    convert (hf t).sub (((hasDerivAt_id t).sub_const a).const_mul (g a)) using 1
    simp
  have hR := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
    (f:=F) (fun z _ => (hd z).differentiableAt) (C:=K*|b-a|)
    (fun z hz => by
      rw [(hd z).deriv,Real.norm_eq_abs]
      exact (hl z hz).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hK))
    (x:=a) (y:=b) left_mem_uIcc right_mem_uIcc
  simpa only [F,sub_self,mul_zero,sub_zero,Real.norm_eq_abs,sub_right_comm (f b) _ (f a),
    mul_assoc,← pow_two,sq_abs] using hR

theorem bounded_power_remainder (k : ℕ) (a b : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |b^(k+2)-a^(k+2)-(k+2:ℕ)*a^(k+1)*(b-a)| ≤
      ((k+2:ℕ):ℝ)*(k+1:ℕ)*M^k*(b-a)^2 := by
  let g (t : ℝ) := ((k+2:ℕ):ℝ)*t^(k+1)
  have hf (t : ℝ) : HasDerivAt (fun t : ℝ => t^(k+2)) (g t) t := by
    simpa [g] using hasDerivAt_pow (k+2) t
  have hg (t : ℝ) : HasDerivAt g (((k+2:ℕ):ℝ)*((k+1:ℕ)*t^k)) t := by
    simpa only [g,Nat.add_sub_cancel] using (hasDerivAt_pow (k+1) t).const_mul ((k+2:ℕ):ℝ)
  apply second_remainder_on_interval _ g a b _ (by positivity) hf (fun t => (hg t).differentiableAt)
  intro t ht
  have ht' : |t| ≤ M := by
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    exact abs_le.mpr ⟨(le_min ha'.1 hb'.1).trans ht.1,ht.2.trans (max_le ha'.2 hb'.2)⟩
  rw [(hg t).deriv,abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((k+2:ℕ):ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ ((k+1:ℕ):ℝ)),mul_assoc]
  gcongr

end
end RFHeisenberg
