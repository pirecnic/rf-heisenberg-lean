import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! A cheap shell among the disjoint bands of thirty layers (W.2--W.3). -/

namespace RFHeisenberg.Chaining
open Filter
noncomputable section

def shellLayers (w : ℝ) : ℕ := ⌈(1+Real.log w)^2⌉₊
def shellSteps (k : ℕ) : ℕ := (k-3)/30

private theorem exp_over_polynomial (a : ℝ) (ha : 0 < a) (t : ℕ) :
    Tendsto (fun x : ℝ => Real.exp (a*x)/x^t) atTop atTop := by
  have h := ((Real.tendsto_exp_div_pow_atTop t).comp (tendsto_id.const_mul_atTop ha)).const_mul_atTop (pow_pos ha t)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change a^t * (Real.exp (a*x)/(a*x)^t) = _
  rw [mul_pow]
  field_simp

/-- The geometric-growth factor beats every fixed polynomial in the ceiling
of `(1+log w)^2`. The lower bound on the number of disjoint rings explicitly
keeps track of both the initial three layers and the floor by thirty. -/
theorem eventual_shell_growth (d : ℕ) {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) :
    ∀ᶠ w : ℝ in atTop, 1+C*((shellLayers w:ℝ)+1)^(d+1) <
      (1+σ/(1+Real.log w))^(shellSteps (shellLayers w)) := by
  let a := σ/120
  have ha : 0 < a := by dsimp [a]; positivity
  have hxlim : Tendsto (fun w : ℝ => 1+Real.log w) atTop atTop :=
    tendsto_const_nhds.add_atTop Real.tendsto_log_atTop
  have hexp := ((exp_over_polynomial a ha (2*(d+1))).comp hxlim).eventually_gt_atTop
    (1+C*3^(d+1))
  filter_upwards [hxlim.eventually_ge_atTop 10, hxlim.eventually_ge_atTop σ, hexp] with w hx10 hxσ he
  let x := 1+Real.log w
  let k := shellLayers w
  let l := shellSteps k
  change 10 ≤ x at hx10
  change σ ≤ x at hxσ
  change 1+C*3^(d+1) < Real.exp (a*x)/x^(2*(d+1)) at he
  change 1+C*((k:ℝ)+1)^(d+1) < (1+σ/x)^l
  have hx : 0 < x := by linarith
  have hkl : x^2 ≤ (k:ℝ) := Nat.le_ceil _
  have hku : (k:ℝ) < x^2+1 := Nat.ceil_lt_add_one (sq_nonneg x)
  have hnat : k ≤ 30*l+32 := by dsimp [l,shellSteps]; omega
  have hsteps : x^2/60 ≤ (l:ℝ) := by
    have h := (show (k:ℝ) ≤ 30*l+32 by exact_mod_cast hnat)
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 10) hx10]
  have hlog : σ/(2*x) ≤ Real.log (1+σ/x) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg (by positivity : 0 ≤ σ/x))
    have hsx : σ/x ≤ 1 := (div_le_one hx).mpr hxσ
    have hs0 : 0 ≤ σ/x := by positivity
    rw [show σ/(2*x) = (σ/x)/2 by rw [div_div, mul_comm x], le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsx)]
  have hlgrow : a*x ≤ (l:ℝ)*Real.log (1+σ/x) := by
    calc
      a*x = (x^2/60)*(σ/(2*x)) := by dsimp [a]; field_simp; ring
      _ ≤ _ := mul_le_mul hsteps hlog (by positivity) (Nat.cast_nonneg l)
  have hu : (k:ℝ)+1 ≤ 3*x^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 10) hx10]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+1) hu (d+1)
  rw [mul_pow, ← pow_mul] at hp
  have hone : 1 ≤ x^(2*(d+1)) := one_le_pow₀ (by linarith)
  have he' := (lt_div_iff₀ (pow_pos hx _)).mp he
  calc
    _ < Real.exp (a*x) := by nlinarith only [mul_le_mul_of_nonneg_left hp hC, hone, he']
    _ ≤ Real.exp ((l:ℝ)*Real.log (1+σ/x)) := Real.exp_le_exp.mpr hlgrow
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- The energy input consists only of monotonicity of the nested regions and
the two scalar bounds in (W.2), with `budget = κ*m*W_*`. -/
theorem eventual_cheap_ring (d : ℕ) {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) :
    ∀ᶠ w : ℝ in atTop, ∀ (E : ℕ → ℝ) (budget : ℝ), 0 < budget → Monotone E →
      (7:ℝ)⁻¹^d * budget ≤ E 3 →
      E (shellLayers w) ≤ E 3+C*((shellLayers w:ℝ)+1)^(d+1)*budget →
      ∃ i : ℕ, 3+30*i+30 ≤ shellLayers w ∧
        E (3+30*i+30)-E (3+30*i) ≤ σ/(1+Real.log w)*E (3+30*i) := by
  have hcoeff : 0 ≤ C*7^d := by positivity
  filter_upwards [eventual_shell_growth d hσ hcoeff, eventually_ge_atTop (Real.exp 2)] with w hw hwe
  have hlogw : 2 ≤ Real.log w := Real.le_log_iff_exp_le (by linarith [Real.exp_pos 2]) |>.mpr hwe
  let k := shellLayers w
  let l := shellSteps k
  let r := 1+σ/(1+Real.log w)
  change 1+C*7^d*((k:ℝ)+1)^(d+1) < r^l at hw
  intro E budget hb hm he₁ he₂
  have hb' : budget ≤ 7^d*E 3 := by
    rw [inv_pow, ← div_eq_inv_mul] at he₁
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0:ℝ) < 7^d)).mp he₁
  have he₃ : 0 < E 3 := lt_of_lt_of_le (mul_pos (by positivity) hb) he₁
  have hk : 3 ≤ k := by
    have h := Nat.le_ceil ((1+Real.log w)^2)
    change (1+Real.log w)^2 ≤ (k:ℝ) at h
    exact_mod_cast (by nlinarith [sq_nonneg (Real.log w)] : (3:ℝ) ≤ k)
  have hlast : 3+30*l ≤ k := by dsimp [l,shellSteps]; omega
  by_contra! hn
  have hind (i : ℕ) (hi : i ≤ l) : r^i*E 3 ≤ E (3+30*i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hprev := ih (by omega)
      have hbad := hn i (by omega)
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      have hmul := mul_le_mul_of_nonneg_left hprev hr0
      rw [pow_succ, show 3+30*(i+1) = 3+30*i+30 by omega]
      dsimp [r] at hmul ⊢
      nlinarith
  have hbig := mul_lt_mul_of_pos_right hw he₃
  have hend := (hind l le_rfl).trans (hm hlast)
  have hupper := mul_le_mul_of_nonneg_left hb' (show 0 ≤ C*((k:ℝ)+1)^(d+1) by positivity)
  change E k ≤ E 3+C*((k:ℝ)+1)^(d+1)*budget at he₂
  nlinarith

end
end RFHeisenberg.Chaining
