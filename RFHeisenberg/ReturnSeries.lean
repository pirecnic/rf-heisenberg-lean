import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Numerical series bounds used in the cubic Green function estimate. -/

open Finset Set MeasureTheory Filter

namespace RFHeisenberg.ReturnSeries

private theorem power_partial {s : ℝ} (hs : s < -1) (N : ℕ) :
    (∑ j ∈ range N, ((j : ℝ) + 10) ^ s) ≤ -(9 : ℝ) ^ (s + 1) / (s + 1) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ s) (Icc 9 (9 + N)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hb : (9 : ℝ) ≤ 9 + N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  calc
    _ = ∑ j ∈ range N, ((9 : ℝ) + ((j + 1 : ℕ) : ℝ)) ^ s := by
      apply sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    _ ≤ ∫ x in (9 : ℝ)..9+N, x ^ s := hanti.sum_le_integral
    _ ≤ ∫ x in Ioi (9 : ℝ), x ^ s := by
      rw [intervalIntegral.integral_of_le hb]
      apply setIntegral_mono_set ((integrableOn_Ioi_rpow_iff (by norm_num : (0:ℝ)<9)).mpr hs)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact Real.rpow_nonneg (by linarith [show 9 < x from hx]) _
      · exact Filter.Eventually.of_forall fun x hx => hx.1
    _ = _ := integral_Ioi_rpow_of_lt hs (by norm_num)

private theorem power_upper {s : ℝ} (hs : s < -1) :
    (∑' j : ℕ, ((j : ℝ) + 10) ^ s) ≤ -(9 : ℝ) ^ (s + 1) / (s + 1) :=
  Real.tsum_le_of_sum_range_le (fun _ => by positivity) (power_partial hs)

private theorem power_summable {s : ℝ} (hs : s < -1) :
    Summable (fun j : ℕ => ((j : ℝ) + 10) ^ s) :=
  summable_of_sum_range_le (fun _ => by positivity) (power_partial hs)

theorem tail_five_halves : (∑' j : ℕ, ((j : ℝ) + 10) ^ (-(5/2):ℝ)) ≤ 2/81 := by
  apply (power_upper (by norm_num : (-(5/2):ℝ) < -1)).trans
  have h : (9:ℝ) ^ (3/2:ℝ) = 27 := by
    rw [show (3/2:ℝ) = (1/2)*(3:ℕ) by norm_num,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 9), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    norm_num
  norm_num [show (-(5/2):ℝ) + 1 = -(3/2) by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 9), h]

theorem tail_three_halves : (∑' j : ℕ, ((j : ℝ) + 10) ^ (-(3/2):ℝ)) ≤ 2/3 := by
  apply (power_upper (by norm_num : (-(3/2):ℝ) < -1)).trans
  norm_num [show (-(3/2):ℝ) + 1 = -(1/2) by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 9),
    ← Real.sqrt_eq_rpow]

/-- Here `p n` is the probability of return after `2*n` steps.
The numerical low modes are upper bounds, so the result applies after
comparison to the five-dimensional walk as well. -/
theorem return_series_bounds (p : ℕ → ℝ) (hn : ∀ j, 0 ≤ p j)
    (h0 : p 0 ≤ 1) (h1 : p 1 ≤ 1/10) (h2 : p 2 ≤ 27/1000)
    (hearly : ∀ j, 3 ≤ j → j ≤ 9 → p j ≤ 109/10000)
    (hlate : ∀ j, 10 ≤ j → p j ≤ 2 * (j : ℝ) ^ (-(5/2):ℝ)) :
    Summable p ∧ Summable (fun j : ℕ => (2*(j : ℝ)+1)*p j) ∧
    (∑' j, p j) < 1.26 ∧ (∑' j : ℕ, (2*(j:ℝ)+1)*p j) < 5.2 := by
  let f (q : ℝ) (j : ℕ) := ((j : ℝ) + 10) ^ q
  let w (j : ℕ) := (2*(j:ℝ)+1)*p j
  have hf : Summable (f (-(5/2))) := power_summable (by norm_num)
  have hg : Summable (f (-(3/2))) := power_summable (by norm_num)
  have hpdom (j : ℕ) : p (j+10) ≤ 2 * f (-(5/2)) j := by
    simpa [f] using hlate (j+10) (by omega)
  have hwdom (j : ℕ) : w (j+10) ≤ 4*f (-(3/2)) j + 2*f (-(5/2)) j := by
    have hk : ((j:ℝ)+10)*f (-(5/2)) j = f (-(3/2)) j := by
      dsimp [f]
      rw [show (-(3/2):ℝ) = 1 + (-(5/2)) by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one]
    calc
      _ ≤ (2*((j:ℝ)+10)+1) * (2*f (-(5/2)) j) := by
        dsimp [w]; push_cast
        exact mul_le_mul_of_nonneg_left (hpdom j) (by positivity)
      _ = _ := by rw [← hk]; ring
  have hwpos j : 0 ≤ w j := mul_nonneg (by positivity) (hn j)
  have hbmain := hf.mul_left 2
  have hsmain := (hg.mul_left 4).add (hf.mul_left 2)
  have hp := hbmain.of_nonneg_of_le (fun j => hn (j+10)) hpdom
  have hw := hsmain.of_nonneg_of_le (fun j => hwpos (j+10)) hwdom
  have hpt : Summable p := (summable_nat_add_iff 10).mp hp
  have hwt : Summable w := (summable_nat_add_iff 10).mp hw
  refine ⟨hpt, hwt, ?_, ?_⟩
  · rw [← hpt.sum_add_tsum_nat_add 10]
    have h := hp.tsum_le_tsum hpdom hbmain
    rw [tsum_mul_left] at h
    have h5 : (∑' j, f (-(5/2)) j) ≤ 2/81 := tail_five_halves
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith [hearly 3 (by decide) (by decide), hearly 4 (by decide) (by decide),
      hearly 5 (by decide) (by decide), hearly 6 (by decide) (by decide),
      hearly 7 (by decide) (by decide), hearly 8 (by decide) (by decide),
      hearly 9 (by decide) (by decide)]
  · change (∑' j, w j) < 5.2
    rw [← hwt.sum_add_tsum_nat_add 10]
    have h := hw.tsum_le_tsum hwdom hsmain
    rw [Summable.tsum_add (hg.mul_left 4) (hf.mul_left 2), tsum_mul_left, tsum_mul_left] at h
    have h5 : (∑' j, f (-(5/2)) j) ≤ 2/81 := tail_five_halves
    have h3 : (∑' j, f (-(3/2)) j) ≤ 2/3 := tail_three_halves
    have hfinite : (∑ j ∈ range 10, w j) ≤ 1 + 3/10 + 5*(27/1000) + 91*(109/10000) := by
      norm_num [Finset.sum_range_succ, w]
      linarith [hearly 3 (by decide) (by decide), hearly 4 (by decide) (by decide),
        hearly 5 (by decide) (by decide), hearly 6 (by decide) (by decide),
        hearly 7 (by decide) (by decide), hearly 8 (by decide) (by decide),
        hearly 9 (by decide) (by decide)]
    linarith

/-- The final multiplication for the cubic Green-function bound, after
bounding each off-origin Green value by `b-1`. -/
theorem green_cube_numerical {b S C : ℝ} (hb1 : 1 ≤ b) (hb : b < 1.26) (hS : S < 5.2)
    (hC : C ≤ b^4 + b*(b-1)*(S-b^2)) : C < 3.703896 := by
  have hb0 : 0 ≤ b := by linarith
  have hb' : b-1 ≤ (0.26:ℝ) := by linarith
  have hp : b*(b-1) ≤ 1.26*0.26 :=
    mul_le_mul hb.le hb' (by linarith) (by norm_num)
  have hc := pow_lt_pow_left₀ hb hb0 (by decide : (3:ℕ) ≠ 0)
  have hs := mul_le_mul_of_nonneg_left hS.le (mul_nonneg hb0 (by linarith : 0 ≤ b-1))
  nlinarith

theorem green_cube_of_pointwise {α : Type*} [DecidableEq α] (o : α) (g : α → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hone : 1 ≤ g o) (hb : g o < 1.26)
    (hoff : ∀ x, x ≠ o → g x ≤ g o - 1)
    (hsum : Summable (fun x => g x ^ 2)) (hs : (∑' x, g x ^ 2) < 5.2) :
    g o * (∑' x, g x ^ 3) < 3.703896 := by
  let b := g o
  have hpoint (x : α) : g x ^ 3 ≤ (b-1) * g x ^ 2 + (if x = o then b^2 else 0) := by
    by_cases hx : x = o
    · subst x; simp [b]; ring_nf; rfl
    · rw [if_neg hx, add_zero]
      have := mul_le_mul_of_nonneg_right (hoff x hx) (sq_nonneg (g x))
      dsimp [b]; nlinarith
  have hi : Summable (fun x : α => if x = o then b^2 else 0) := (hasSum_ite_eq o (b^2)).summable
  have hm := (hsum.mul_left (b-1)).add hi
  have hcube := hm.of_nonneg_of_le (fun x => pow_nonneg (hg x) 3) hpoint
  have hbound := hcube.tsum_le_tsum hpoint hm
  rw [Summable.tsum_add (hsum.mul_left (b-1)) hi, tsum_mul_left, tsum_ite_eq] at hbound
  apply green_cube_numerical hone hb hs
  have := mul_le_mul_of_nonneg_left hbound (hg o)
  dsimp [b] at this
  nlinarith

end RFHeisenberg.ReturnSeries
