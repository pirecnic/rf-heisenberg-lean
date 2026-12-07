import RFHeisenberg.ObservedBadProbability
import RFHeisenberg.PinnedBlockMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Frame-size losses are smaller than every positive power of the wall width. -/
namespace RFHeisenberg.Collar
open Real Filter Chaining
noncomputable section
variable {d : ℕ}

theorem seedTubeFactor_subpower (d : ℕ) {s : ℝ} (hs : 0<s) :
    Tendsto (fun w : ℕ => (seedTubeFactor d (shellLayers w):ℝ)/(w:ℝ)^s) atTop (nhds 0) := by
  let L (w : ℕ) := Real.log (w:ℝ)
  let B : ℝ := ((200*d+1:ℕ):ℝ)*6*11^d
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  have hlim := ((isLittleO_log_rpow_rpow_atTop ((2*(d+1):ℕ):ℝ) hs).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hb : Tendsto (fun w : ℕ => B*(L w)^(2*(d+1))/(w:ℝ)^s) atTop (nhds 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,L,mul_div_assoc,mul_zero] using hlim.const_mul B
  apply squeeze_zero' _ _ hb
  · filter_upwards with w
    positivity
  · filter_upwards [hlog] with w hw
    change 1≤L w at hw
    have hk : (shellLayers w:ℝ) ≤ 5*(L w)^2 := by
      have hh := Nat.ceil_lt_add_one (sq_nonneg (1+L w))
      change (shellLayers w:ℝ) < (1+L w)^2+1 at hh
      have hws := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hw
      nlinarith [sq_nonneg (L w-1)]
    have hsq := one_le_pow₀ hw (n:=2)
    have hfactor : (seedTubeFactor d (shellLayers w):ℝ) ≤
        (((200*d+1:ℕ):ℝ)*(6*(L w)^2))*(11*(L w)^2)^d := by
      simp only [seedTubeFactor,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
      norm_num only [Nat.cast_ofNat]
      gcongr <;> nlinarith only [hk,hsq]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply hfactor.trans
    apply le_of_eq
    unfold B
    rw [mul_pow,← pow_mul]
    ring

theorem wallWidth_tendsto : Tendsto wallWidth (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2)).comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_apply,wallWidth,Real.rpow_two] using tendsto_nat_ceil_atTop.comp h

/-- With the paper's rounded wall width, multiplying the exact tube cardinality
factor by any positive power of the disorder ratio tends to zero. -/
theorem wall_seed_factor_vanish (d : ℕ) {s : ℝ} (hs : 0<s) :
    Tendsto (fun l : ℝ => (seedTubeFactor d (shellLayers (wallWidth l)):ℝ)*l^s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let a := s/2
  have ha : 0<a := by dsimp [a]; positivity
  have h := (seedTubeFactor_subpower d ha).comp wallWidth_tendsto
  apply squeeze_zero' _ _ (show Tendsto
    (fun l : ℝ => ((seedTubeFactor d (shellLayers (wallWidth l)):ℝ)/(wallWidth l:ℝ)^a)*2^a)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) from by simpa only [zero_mul] using h.mul_const (2^a))
  · filter_upwards [self_mem_nhdsWithin] with l hl
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hl) _)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with l hl
    have hl0 : 0<l := hl.1
    have hlinv := (one_le_inv₀ hl0).mpr hl.2.le
    have hlow := Nat.le_ceil (l⁻¹^2)
    have hup := Nat.ceil_lt_add_one (sq_nonneg l⁻¹)
    have hw : 0<(wallWidth l:ℝ) := by change 0<(⌈l⁻¹^2⌉₊:ℝ); positivity
    have hwidth : (wallWidth l:ℝ)*l^2≤2 := by
      have hlinv2 := one_le_pow₀ hlinv (n:=2)
      have h : (wallWidth l:ℝ)≤2*l⁻¹^2 := by change (⌈l⁻¹^2⌉₊:ℝ)≤_; linarith
      have hh := mul_le_mul_of_nonneg_right h (sq_nonneg l)
      convert hh using 1
      field_simp
    have hp := Real.rpow_le_rpow (mul_nonneg hw.le (sq_nonneg l)) hwidth ha.le
    rw [Real.mul_rpow hw.le (sq_nonneg l),← Real.rpow_natCast l 2,← Real.rpow_mul hl0.le] at hp
    norm_num only [Nat.cast_ofNat] at hp
    rw [show (2:ℝ)*a=s by dsimp [a]; ring] at hp
    rw [div_mul_eq_mul_div,le_div_iff₀ (Real.rpow_pos_of_pos hw _)]
    calc
      _ = (seedTubeFactor d (shellLayers (wallWidth l)):ℝ)*((wallWidth l:ℝ)^a*l^s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

/-- In dimensions four and above, the square root of the microscopic occupancy
divided by the wall energy is bounded independently of the width. -/
theorem wall_occupancy_ratio (hd : 4≤d) {w : ℕ} (hw : 0<w) :
    Real.sqrt (((2*w)^d:ℕ):ℝ)/(w:ℝ)^(d-2) ≤ (2:ℝ)^((d:ℝ)/2) := by
  have hpos : 0<(w:ℝ) := Nat.cast_pos.mpr hw
  have hw₁ : (1:ℝ)≤w := by exact_mod_cast hw
  have hd' : (4:ℝ)≤d := by exact_mod_cast hd
  have he : (d:ℝ)/2≤((d-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2≤d)]
    push_cast
    linarith
  have hp := Real.rpow_le_rpow_of_exponent_le hw₁ he
  rw [Real.rpow_natCast] at hp
  apply (div_le_iff₀ (pow_pos hpos _)).2
  calc
    Real.sqrt (((2*w)^d:ℕ):ℝ) = (2:ℝ)^((d:ℝ)/2)*(w:ℝ)^((d:ℝ)/2) := by
      push_cast
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity),Real.mul_rpow (by norm_num) hpos.le]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- The normalized noise amplitude in the F.2 threshold tends to zero at the
physical wall width. This proves that every fixed positive per-seed threshold
eventually dominates the required entropy budget. -/
theorem wall_contour_noise_vanish (hd : 4≤d) :
    Tendsto (fun l : ℝ => (seedTubeFactor d (shellLayers (wallWidth l)):ℝ)*l*
      (Real.sqrt (((2*wallWidth l)^d:ℕ):ℝ)/(wallWidth l:ℝ)^(d-2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let F := fun l : ℝ => (seedTubeFactor d (shellLayers (wallWidth l)):ℝ)*l
  have hF : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.rpow_one] using wall_seed_factor_vanish d (show (0:ℝ)<1 by norm_num)
  apply squeeze_zero' _ _ (show Tendsto (fun l => F l*(2:ℝ)^((d:ℝ)/2)) _ (nhds 0) from
    by simpa only [zero_mul] using hF.mul_const ((2:ℝ)^((d:ℝ)/2)))
  · filter_upwards [self_mem_nhdsWithin] with l hl
    have hl' : 0<l := hl
    positivity
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with l hl
    have hw := (Wall.wallWidth_bounds hl.1 hl.2.le).1
    exact mul_le_mul_of_nonneg_left (wall_occupancy_ratio hd hw)
      (mul_nonneg (Nat.cast_nonneg _) hl.1.le)

/-- The explicit hypothesis of the all-sizes contour bound eventually holds
at physical strength `J*l` against each fixed positive multiple of the wall
energy, for all positive couplings simultaneously. -/
theorem eventual_wall_contour_threshold (hd : 4≤d) {α : ℝ} (hα : 0<α) :
    ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ J : ℝ, 0<J →
      let w := wallWidth l
      let F := seedTubeFactor d (shellLayers w)
      allSizesThreshold d*(F:ℝ)*((J*l)*Real.sqrt (((2*w)^d:ℕ):ℝ)) ≤
        J*(α*(w:ℝ)^(d-2)) := by
  have h := (wall_contour_noise_vanish hd).const_mul (allSizesThreshold d)
  have he := h.eventually_lt_const (show allSizesThreshold d*0<α by simpa using hα)
  filter_upwards [he,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with l hl hsmall
  intro J hJ w F
  have hw := (Wall.wallWidth_bounds hsmall.1 hsmall.2.le).1
  have hp : 0<(w:ℝ)^(d-2) := pow_pos (Nat.cast_pos.mpr hw) _
  change allSizesThreshold d*((F:ℝ)*l*(Real.sqrt (((2*w)^d:ℕ):ℝ)/(w:ℝ)^(d-2)))<α at hl
  have hdiv : (allSizesThreshold d*F*l*Real.sqrt (((2*w)^d:ℕ):ℝ))/(w:ℝ)^(d-2)<α := by
    convert hl using 1
    ring
  have hclean := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).1 hdiv).le hJ.le
  convert hclean using 1
  ring

/-- The full F.2 exponential term tends to zero at the rounded wall width,
with the physical coupling in both the energy threshold and the noise. -/
theorem wall_contour_exponential_vanish (hd : 4≤d) {α J : ℝ} (hα : 0<α) (hJ : 0<J) :
    Tendsto (fun l : ℝ =>
      let w := wallWidth l
      let F := seedTubeFactor d (shellLayers w)
      allSizesPrefactor d*Real.exp (-(allSizesRate d/2)*
        ((J*(α*(w:ℝ)^(d-2)))/((F:ℝ)*((J*l)*Real.sqrt (((2*w)^d:ℕ):ℝ))))^2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let n := fun l : ℝ =>
    let w := wallWidth l
    (seedTubeFactor d (shellLayers w):ℝ)*l*(Real.sqrt (((2*w)^d:ℕ):ℝ)/(w:ℝ)^(d-2))
  have hn : Tendsto n (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨wall_contour_noise_vanish hd, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with l hl
    have hw := (Wall.wallWidth_bounds hl.1 hl.2.le).1
    have hl' := hl.1
    change (0:ℝ) < n l
    dsimp [n,seedTubeFactor]
    positivity
  have hq := (tendsto_inv_nhdsGT_zero.comp hn).const_mul_atTop hα
  have hs := (tendsto_pow_atTop (n:=2) (by decide)).comp hq
  have hrate := (allSizesConstants_pos (d:=d) (by omega)).2.1
  have he := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))).const_mul
    (allSizesPrefactor d)
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with l
  dsimp [n]
  congr 3
  rw [mul_inv, mul_inv, inv_div]
  field_simp [hJ.ne']

end
end RFHeisenberg.Collar
