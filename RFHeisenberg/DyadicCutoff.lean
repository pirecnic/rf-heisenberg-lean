import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The first dyadic length whose surface-scale budget exceeds `K*n`. -/

namespace RFHeisenberg.Chaining

private theorem cutoff_exists {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    ∃ j : ℕ, x < ((2:ℝ)^j)^(d-1) := by
  have h : (1:ℝ) < 2^(d-1) := one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt x h
  exact ⟨j, by simpa [← pow_mul, Nat.mul_comm j] using hj⟩

noncomputable def dyadicCutoff {d : ℕ} (hd : 2 ≤ d) (K n : ℝ) : ℕ := by
  classical
  exact Nat.find (cutoff_exists hd (K*n))

theorem dyadicCutoff_stop {d : ℕ} (hd : 2 ≤ d) (K n : ℝ) :
    K*n < ((2:ℝ)^(dyadicCutoff hd K n))^(d-1) := by
  classical
  exact Nat.find_spec (cutoff_exists hd (K*n))

theorem dyadicCutoff_before {d j : ℕ} (hd : 2 ≤ d) {K n : ℝ} (hj : j < dyadicCutoff hd K n) :
    ((2:ℝ)^j)^(d-1) ≤ K*n := by
  classical
  exact le_of_not_gt (Nat.find_min (cutoff_exists hd (K*n)) hj)

theorem dyadicCutoff_size {d : ℕ} (hd : 2 ≤ d) {K n : ℝ} (hKn : 1 ≤ K*n) :
    (2:ℝ)^(dyadicCutoff hd K n) ≤ 2*(K*n)^((d-1:ℕ):ℝ)⁻¹ := by
  have hnext := dyadicCutoff_stop hd K n
  generalize hL : dyadicCutoff hd K n = l at *
  cases l with
  | zero => simp at hnext; linarith
  | succ j =>
    have hj : j < dyadicCutoff hd K n := by omega
    have hpow := dyadicCutoff_before hd hj
    have hroot := Real.rpow_le_rpow (by positivity) hpow
      (inv_nonneg.mpr (Nat.cast_nonneg (d-1) : (0:ℝ) ≤ _))
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hroot
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hroot (by norm_num)

/-- At each layer strictly before the cutoff at least one full unit of
the rescaled counting budget remains. -/
theorem dyadicCutoff_before_ratio {d j : ℕ} (hd : 2 ≤ d) {K n : ℝ}
    (hj : j < dyadicCutoff hd K n) :
    1 ≤ (K*n)/(((2:ℝ)^j)^(d-1)) := by
  rw [le_div_iff₀ (by positivity), one_mul]
  exact dyadicCutoff_before hd hj

end RFHeisenberg.Chaining
