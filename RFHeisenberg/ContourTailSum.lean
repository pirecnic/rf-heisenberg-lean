import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! The passage from a stretched-exponential probability bound at each
positive contour size (F.1) to a bound simultaneous in all sizes (F.2).
-/

open MeasureTheory Set

namespace RFHeisenberg.Chaining

/-- For every positive exponent, exponential decay in that power is summable
over the positive integers. Compare with a power series of exponent (>1). -/
theorem summable_stretched_exponential {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    Summable (fun m : ℕ => Real.exp (-a * ((m : ℝ)+1)^q)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/q)
  have hkq : 1 < q*(k : ℝ) := by
    have h := (div_lt_iff₀ hq).mp hk
    linarith
  have hs := (Real.summable_one_div_nat_add_rpow 1 (q*(k : ℝ))).mpr hkq
  refine (hs.mul_left ((k.factorial : ℝ)/a^k)).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
  intro m
  let x : ℝ := (m : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hp : 0 < a*x^q := mul_pos ha (Real.rpow_pos_of_pos hx _)
  have hlow := Real.pow_div_factorial_le_exp (a*x^q) hp.le k
  change Real.exp (-a * x^q) ≤ (k.factorial : ℝ)/a^k * (1/|x|^(q*(k : ℝ)))
  rw [abs_of_pos hx, Real.rpow_mul hx.le, Real.rpow_natCast, neg_mul,
    Real.exp_neg, inv_eq_one_div]
  rw [mul_pow] at hlow
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  have hab : 0 < a^k := pow_pos ha k
  have hxb : 0 < (x^q)^k := pow_pos (Real.rpow_pos_of_pos hx _) k
  have hexp := Real.exp_pos (a*x^q)
  apply (div_le_iff₀ hexp).2
  have hh := (div_le_iff₀ hfac).mp hlow
  field_simp
  simpa only [mul_comm (x^q) a, mul_comm (Real.exp (a*x^q))] using hh

/-- The prefactor depends only on the baseline exponent and rate. In
particular it is independent of the stronger rate (b) used in the tail. -/
theorem simultaneous_contour_size_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → Set Ω) {q b₀ b C : ℝ} (hq : 0 < q) (h₀ : 0 < b₀)
    (hb : b₀ ≤ b) (hC : 0 ≤ C)
    (hA : ∀ m, μ (A m) ≤ ENNReal.ofReal (C * Real.exp (-b * ((m : ℝ)+1)^q))) :
    μ (⋃ m, A m) ≤ ENNReal.ofReal
      ((C * Real.exp (-b/2)) * ∑' m : ℕ, Real.exp (-(b₀/2) * ((m : ℝ)+1)^q)) := by
  let T (m : ℕ) := Real.exp (-(b₀/2) * ((m : ℝ)+1)^q)
  have hT : Summable T := summable_stretched_exponential (by linarith) hq
  let K := C * Real.exp (-b/2)
  have hK : 0 ≤ K := mul_nonneg hC (Real.exp_pos _).le
  have hp (m : ℕ) : μ (A m) ≤ ENNReal.ofReal (K*T m) := by
    refine (hA m).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [K,T]
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    have hx : 1 ≤ ((m : ℝ) + 1)^q := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) hq.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (le_trans zero_le_one hx),
      mul_nonneg (h₀.trans_le hb).le (sub_nonneg.mpr hx)]
  refine (measure_iUnion_le A).trans ((ENNReal.tsum_le_tsum hp).trans_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hK (Real.exp_pos _).le) (hT.mul_left K),
    tsum_mul_left]

end RFHeisenberg.Chaining
