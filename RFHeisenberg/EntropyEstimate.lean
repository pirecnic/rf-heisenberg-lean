import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Scale-uniform logarithmic bound for the finite codes in (F.5). -/

namespace RFHeisenberg.Chaining

theorem choose_le_weighted_exp (m k : ℕ) {r : ℝ} (hr : 0 < r) :
    (m.choose k : ℝ) ≤ r^k * Real.exp (m/r) := by
  calc
    _ ≤ (m:ℝ)^k/k.factorial := Nat.choose_le_pow_div _ _
    _ = r^k * ((m/r)^k / k.factorial) := by
      rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) k) (by positivity)

def fixedCodeCount (d q T : ℕ) : ℕ := (d*8^2)^q * 2^(d*q) * (T+d*q).choose (d*q)

/-- `R=n/s^(d-1)` below. The constant multiplying `R*(1+log s)`
depends only on the dimension and on the prescribed bound `C` for `q/R`. -/
noncomputable def codeEntropyConstant (d : ℕ) (C : ℝ) : ℝ :=
  C * (Real.log ((d:ℝ)*64) + d*Real.log 2 + d*(d-2:ℕ) + 5*d) + 3

theorem fixedCodeCount_le_exp {d q T : ℕ} {C n s : ℝ} (hd : 2 ≤ d)
    (hC : 0 ≤ C) (hn : 0 ≤ n) (hs : 1 ≤ s)
    (hq : (q:ℝ) ≤ C * (n/s^(d-1)))
    (hT : (T:ℝ) ≤ 4*d*q + 3*n/s) :
    (fixedCodeCount d q T : ℝ) ≤
      Real.exp (codeEntropyConstant d C * (n/s^(d-1)) * (1+Real.log s)) := by
  let r := s^(d-2)
  let R := n/s^(d-1)
  have hs0 : 0 < s := by linarith
  have hr1 : 1 ≤ r := one_le_pow₀ hs
  have hr : 0 < r := by linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hbase : 0 < (d:ℝ)*64 := by positivity
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg hs
  have hratio : (n/s)/r = R := by
    dsimp [r, R]
    rw [div_div, show d-1 = (d-2)+1 by omega, pow_succ, mul_comm s]
  have hmass : ((T + d*q : ℕ):ℝ)/r ≤ 5*d*q + 3*R := by
    push_cast
    calc
      _ ≤ (5*d*q + 3*(n/s))/r := by
        apply div_le_div_of_nonneg_right _ hr.le
        rw [mul_div_assoc] at hT
        linarith
      _ = (5*d*q)/r + 3*R := by rw [add_div, ← hratio]; ring
      _ ≤ _ := by gcongr; exact div_le_self (by positivity) hr1
  have hmajor : (fixedCodeCount d q T : ℝ) ≤
      Real.exp ((q:ℝ)*Real.log ((d:ℝ)*64) + (d*q:ℕ)*Real.log 2
        + (d*q:ℕ)*Real.log r + ((T+d*q:ℕ):ℝ)/r) := by
    have hh := choose_le_weighted_exp (T+d*q) (d*q) hr
    calc
      _ ≤ ((d:ℝ)*64)^q * (2:ℝ)^(d*q) * (r^(d*q)*Real.exp (((T+d*q:ℕ):ℝ)/r)) := by
        unfold fixedCodeCount
        push_cast
        simpa using mul_le_mul_of_nonneg_left hh (by positivity :
          0 ≤ ((d:ℝ)*64)^q * (2:ℝ)^(d*q))
      _ = _ := by
        simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_log hbase, Real.exp_log (by norm_num : (0:ℝ)<2),
          Real.exp_log hr]
        ring
  apply hmajor.trans
  apply Real.exp_le_exp.mpr
  have hlogr : Real.log r = (d-2:ℕ)*Real.log s := Real.log_pow _ _
  rw [hlogr]
  push_cast
  have hcoef : 0 ≤ Real.log ((d:ℝ)*64) + d*Real.log 2 + d*((d-2:ℕ):ℝ)*Real.log s + 5*d := by
    have hlog := Real.log_nonneg (show 1 ≤ (d:ℝ)*64 by exact_mod_cast (by omega : 1 ≤ d*64))
    positivity
  have hqmul := mul_le_mul_of_nonneg_right hq hcoef
  change (q:ℝ) * _ ≤ (C*R) * _ at hqmul
  have hx : 0 ≤ C*(Real.log ((d:ℝ)*64)+d*Real.log 2+5*d)+3 := by
    have hlog := Real.log_nonneg (show 1 ≤ (d:ℝ)*64 by exact_mod_cast (by omega : 1 ≤ d*64))
    positivity
  have hrest : 0 ≤ C*((d:ℝ)*((d-2:ℕ):ℝ))*R +
      (C*(Real.log ((d:ℝ)*64)+d*Real.log 2+5*d)+3)*R*Real.log s := by positivity
  change _ ≤ codeEntropyConstant d C * R * (1+Real.log s)
  unfold codeEntropyConstant
  push_cast at hmass
  linarith

theorem codeCount_sum_le_exp {d Q : ℕ} (T : ℕ → ℕ) {C n s : ℝ} (hd : 2 ≤ d)
    (hC : 0 ≤ C) (hn : 0 ≤ n) (hs : 1 ≤ s)
    (hQ : (Q:ℝ) ≤ C * (n/s^(d-1)))
    (hT : ∀ q ≤ Q, (T q : ℝ) ≤ 4*d*q + 3*n/s) :
    (∑ q ∈ Finset.range (Q+1), (fixedCodeCount d q (T q) : ℝ)) ≤
      Real.exp ((codeEntropyConstant d C+C) * (n/s^(d-1)) * (1+Real.log s)) := by
  let R := n/s^(d-1)
  let H := codeEntropyConstant d C * R * (1+Real.log s)
  have hQ' : (Q:ℝ) ≤ C*R := hQ
  have hmass : (Q:ℝ) + H ≤ (codeEntropyConstant d C+C)*R*(1+Real.log s) := by
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hx := mul_nonneg (mul_nonneg hC hR) (Real.log_nonneg hs)
    dsimp [H]; linarith
  calc
    _ ≤ ∑ _q ∈ Finset.range (Q+1), Real.exp H := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' : q ≤ Q := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
      exact fixedCodeCount_le_exp hd hC hn hs ((by exact_mod_cast hq' : (q:ℝ) ≤ Q).trans hQ) (hT q hq')
    _ = ((Q:ℝ)+1)*Real.exp H := by simp
    _ ≤ Real.exp (Q:ℝ)*Real.exp H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hmass

theorem log_codeCount_sum_le {d Q : ℕ} (T : ℕ → ℕ) {C n s : ℝ} (hd : 2 ≤ d)
    (hC : 0 ≤ C) (hn : 0 ≤ n) (hs : 1 ≤ s)
    (hQ : (Q:ℝ) ≤ C * (n/s^(d-1)))
    (hT : ∀ q ≤ Q, (T q : ℝ) ≤ 4*d*q + 3*n/s) :
    Real.log (∑ q ∈ Finset.range (Q+1), (fixedCodeCount d q (T q) : ℝ)) ≤
      (codeEntropyConstant d C+C) * (n/s^(d-1)) * (1+Real.log s) := by
  have hpos : 0 < ∑ q ∈ Finset.range (Q+1), (fixedCodeCount d q (T q) : ℝ) := by
    apply lt_of_lt_of_le (b := (fixedCodeCount d 0 (T 0):ℝ)) (by simp [fixedCodeCount])
    exact Finset.single_le_sum (f := fun q => (fixedCodeCount d q (T q):ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ Q))
  exact (Real.log_le_iff_le_exp hpos).mpr (codeCount_sum_le_exp T hd hC hn hs hQ hT)

end RFHeisenberg.Chaining
