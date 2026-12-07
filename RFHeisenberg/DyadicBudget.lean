import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Dyadic layer thresholds in (F.1)

The entropy threshold decays from the finest end and the deviation threshold
from the coarsest end. Both can be summed with constants independent of the
number of projection layers.
-/

open scoped BigOperators
namespace RFHeisenberg.Chaining

private theorem sqrt_two_pow (j : ℕ) : Real.sqrt ((2:ℝ)^j) = (Real.sqrt 2)^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem inv_sqrt_two_le : (Real.sqrt 2)⁻¹ ≤ 3/4 := by
  rw [← one_div, div_le_iff₀ (by positivity : 0 < Real.sqrt 2)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem finite_weighted_geometric (J : ℕ) :
    (∑ j ∈ Finset.range J, ((j : ℝ)+1)*(3/4 : ℝ)^j) =
      16 - (4*(J : ℝ)+16)*(3/4 : ℝ)^J := by
  induction J with
  | zero => norm_num
  | succ J ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- Sum of the entropy part of the dyadic thresholds for all d ≥ 3. -/
theorem entropy_threshold_sum (d J : ℕ) (hd : 3 ≤ d) :
    (∑ j ∈ Finset.range J, Real.sqrt (((j : ℝ)+1) / (2:ℝ)^(j*(d-2)))) ≤ 16 := by
  have hterm (j : ℕ) : Real.sqrt (((j : ℝ)+1)/(2:ℝ)^(j*(d-2))) ≤
      ((j : ℝ)+1)*(3/4 : ℝ)^j := by
    have hj : j ≤ j*(d-2) := by calc
      j = j*1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hden : (2:ℝ)^j ≤ 2^(j*(d-2)) := pow_le_pow_right₀ (by norm_num) hj
    have hs : Real.sqrt ((j : ℝ)+1) ≤ (j : ℝ)+1 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
    calc
      _ ≤ Real.sqrt (((j : ℝ)+1) / (2:ℝ)^j) := by
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = Real.sqrt ((j : ℝ)+1) * ((Real.sqrt 2)⁻¹)^j := by
        rw [Real.sqrt_div (by positivity), sqrt_two_pow, div_eq_mul_inv, inv_pow]
      _ ≤ _ := mul_le_mul hs (pow_le_pow_left₀ (by positivity) inv_sqrt_two_le j)
        (by positivity) (by positivity)
  refine (Finset.sum_le_sum (fun j _ => hterm j)).trans ?_
  rw [finite_weighted_geometric]
  exact sub_le_self _ (by positivity)

/-- Sum of the threshold proportional to square root of scale / last scale. -/
theorem deviation_threshold_sum (J : ℕ) :
    (∑ j ∈ Finset.range J, Real.sqrt ((2:ℝ)^j / 2^J)) ≤ 3 := by
  induction J with
  | zero => simp
  | succ J ih =>
    let r : ℝ := (Real.sqrt 2)⁻¹
    have step (j : ℕ) : Real.sqrt ((2:ℝ)^j / 2^(J+1)) =
        Real.sqrt ((2:ℝ)^j / 2^J) * r := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
        sqrt_two_pow (J+1), sqrt_two_pow J, pow_succ]
      dsimp [r]
      field_simp
    simp_rw [step]
    rw [← Finset.sum_mul, Finset.sum_range_succ, div_self (by positivity), Real.sqrt_one]
    calc
      _ ≤ (3+1)*r := mul_le_mul_of_nonneg_right (add_le_add_right ih _) (by positivity)
      _ ≤ (3+1)*(3/4 : ℝ) := mul_le_mul_of_nonneg_left inv_sqrt_two_le (by positivity)
      _ = 3 := by norm_num

/-- Allocating one sixth of the deviation coefficient suffices once
the desired threshold exceeds 32 times the entropy coefficient. -/
theorem total_threshold_budget (d J : ℕ) (hd : 3 ≤ d) (A u n : ℝ)
    (hA : 0 ≤ A) (hn : 0 ≤ n) (hu : 32*A ≤ u) :
    (∑ j ∈ Finset.range J,
      (A*n*Real.sqrt (((j : ℝ)+1)/(2:ℝ)^(j*(d-2))) +
       (u*n/6)*Real.sqrt ((2:ℝ)^j/2^J))) ≤ u*n := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (entropy_threshold_sum d J hd) (mul_nonneg hA hn)
  have hu' : 0 ≤ u := by linarith
  have h₂ := mul_le_mul_of_nonneg_left (deviation_threshold_sum J) (by positivity : 0 ≤ u*n/6)
  nlinarith [mul_le_mul_of_nonneg_right hu hn]

/-- The first part of the threshold cancels the logarithm of the number of
links, while the second gives the same tail exponent at every level. Here
`v*n*2^j` is the denominator in the single-link tail exponent. -/
theorem entropy_paid_layer_probability (d j J : ℕ) (hd : 3 ≤ d)
    (A u n v H : ℝ) (hA : 0 ≤ A) (hu : 0 ≤ u) (hn : 0 < n) (hv : 0 < v)
    (hH : H ≤ A^2*n*((j : ℝ)+1)/(v*(2:ℝ)^(j*(d-1)))) :
    Real.exp (H - (A*n*Real.sqrt (((j : ℝ)+1)/(2:ℝ)^(j*(d-2))) +
      (u*n/6)*Real.sqrt ((2:ℝ)^j/2^J))^2 / (v*n*2^j)) ≤
      Real.exp (-(u/6)^2*n/(v*2^J)) := by
  let a := A*n*Real.sqrt (((j : ℝ)+1)/(2:ℝ)^(j*(d-2)))
  let b := (u*n/6)*Real.sqrt ((2:ℝ)^j/2^J)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hexp : j*(d-1) = j*(d-2)+j := by
    rw [show d-1 = d-2+1 by omega, Nat.mul_add, Nat.mul_one]
  have he : a^2/(v*n*2^j) = A^2*n*((j : ℝ)+1)/(v*(2:ℝ)^(j*(d-1))) := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (by positivity), hexp, pow_add]
    field_simp
  have hs : b^2/(v*n*2^j) = (u/6)^2*n/(v*2^J) := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hsum := div_le_div_of_nonneg_right
    (show a^2+b^2 ≤ (a+b)^2 by nlinarith [mul_nonneg ha hb])
    (by positivity : 0 ≤ v*n*2^j)
  rw [add_div, hs] at hsum
  rw [← he] at hH
  apply Real.exp_le_exp.mpr
  change H - (a+b)^2/(v*n*2^j) ≤ _
  rw [neg_mul, neg_div]
  linarith only [hsum, hH]

/-- Eliminate the number of levels from the union bound. If the last scale
is at most (B n^p) and (p≤1/2), the remaining exponent is (n^{1-p}).
At (p=1/(d-1)) this gives the size exponent of (F.1). -/
theorem absorb_layer_count (L : ℕ) (n B p r r₀ : ℝ) (hn : 1 ≤ n) (hB : 0 < B)
    (hp : p ≤ 1/2) (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hscale : (2:ℝ)^L ≤ B*n^p) :
    (L : ℝ)*Real.exp (-r*n/(2:ℝ)^L) ≤ (2*B^2/r₀)*Real.exp (-r*n^(1-p)/(2*B)) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hnq : 0 < n^(1-p) := Real.rpow_pos_of_pos hn' _
  have hnprod : n^p * n^(1-p) = n := by
    rw [← Real.rpow_add hn', show p+(1-p)=1 by ring, Real.rpow_one]
  have hL : (L : ℝ) ≤ B*n^(1-p) := by
    have hL₂ : (L : ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    exact hL₂.trans (hscale.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hB.le))
  let x := r*n^(1-p)/(2*B)
  have hr' : 0 < r := hr₀.trans_le hr
  have hfull : -r*n/(2:ℝ)^L ≤ -2*x := by
    dsimp [x]
    have hc := mul_le_mul_of_nonneg_right hscale hnq.le
    rw [mul_assoc, hnprod] at hc
    field_simp
    nlinarith only [hc]
  have hL' : (L : ℝ) ≤ (2*B^2/r₀)*Real.exp x := by
    have hs : B*n^(1-p) ≤ (2*B^2/r₀)*x := by
      dsimp [x]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hB.le hnq.le)]
    refine hL.trans (hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    linarith only [Real.add_one_le_exp x]
  calc
    _ ≤ ((2*B^2/r₀)*Real.exp x)*Real.exp (-2*x) := mul_le_mul hL'
      (Real.exp_le_exp.mpr hfull) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [x]; ring

end RFHeisenberg.Chaining
