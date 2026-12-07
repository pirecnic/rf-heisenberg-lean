import RFHeisenberg.WallContourScale

/-! Quantitative F.2 tail with the physical field and wall-energy normalizations. -/
namespace RFHeisenberg.Collar
open Chaining Filter

private theorem eventually_exp_inv_le_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0), Real.exp (-a/l) ≤ l^m := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) a ha).comp
    tendsto_inv_nhdsGT_zero
  have hlim : Tendsto (fun l : ℝ => Real.exp (-a/l)/l^m)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply he.congr'
    filter_upwards with l
    simp [div_eq_mul_inv, Real.rpow_natCast, mul_comm]
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1),
    self_mem_nhdsWithin] with l h hl
  have hl' : 0 < l := hl
  simpa using ((div_lt_iff₀ (pow_pos hl' m)).mp h).le

/-- For each fixed wall-energy threshold and fixed moment order, the contour
tail decays at least as that power of the disorder ratio. The interval of
disorder ratios works simultaneously for every coupling J. -/
theorem wall_contour_exponential_le_power {d : ℕ} (hd : 4 ≤ d)
    {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∀ᶠ l : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ J : ℝ, 0 < J →
      let w := wallWidth l
      let F := (seedTubeFactor d (shellLayers w) : ℝ)
      allSizesPrefactor d*Real.exp (-(allSizesRate d/2)*
        ((J*(α*(w:ℝ)^(d-2)))/(F*((J*l)*Real.sqrt (((2*w)^d:ℕ):ℝ))))^2)
      ≤ allSizesPrefactor d*l^m := by
  let K : ℝ := (2:ℝ)^((d:ℝ)/2)
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hconst := allSizesConstants_pos (d:=d) (by omega)
  let a := (allSizesRate d/2)*(α/K)^2
  have ha : 0 < a := mul_pos hconst.2.1 (sq_pos_of_pos (div_pos hα hK))
  have hFsmall := (wall_seed_factor_vanish d (by norm_num : (0:ℝ)<1/2)).eventually_lt_const
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hFsmall, eventually_exp_inv_le_pow ha m,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with l hsmall hexp hl
  intro J hJ w F
  have hl' := hl.1
  have hw : 0 < w := (Wall.wallWidth_bounds hl' hl.2.le).1
  have hF : 0 < F := by dsimp [F, seedTubeFactor]; positivity
  let W := (w:ℝ)^(d-2)
  let v := Real.sqrt (((2*w)^d:ℕ):ℝ)
  have hW : 0 < W := pow_pos (Nat.cast_pos.mpr hw) _
  have hv : 0 < v := by dsimp [v]; positivity
  have hvW : v/W ≤ K := wall_occupancy_ratio hd hw
  have hroot : F*Real.sqrt l ≤ 1 := by simpa only [Real.sqrt_eq_rpow] using hsmall.le
  have hFl : F*l ≤ Real.sqrt l := by
    have h := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg l)
    simpa only [mul_assoc, Real.mul_self_sqrt hl'.le, one_mul] using h
  have hden : F*l*(v/W) ≤ K*Real.sqrt l := by
    simpa only [mul_comm K] using mul_le_mul hFl hvW (div_nonneg hv.le hW.le) (Real.sqrt_nonneg _)
  have hq : α/(K*Real.sqrt l) ≤ (J*(α*W))/(F*((J*l)*v)) := by
    calc
      _ ≤ α/(F*l*(v/W)) := div_le_div_of_nonneg_left hα.le (by positivity) hden
      _ = _ := by field_simp [hJ.ne',hW.ne']
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ α/(K*Real.sqrt l)) hq 2
  have hmax : -(allSizesRate d/2)*((J*(α*W))/(F*((J*l)*v)))^2 ≤ -a/l := by
    calc
      _ ≤ -(allSizesRate d/2)*(α/(K*Real.sqrt l))^2 :=
        mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hconst.2.1.le)
      _ = -a/l := by dsimp [a]; rw [div_pow, mul_pow, Real.sq_sqrt hl'.le]; ring
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hmax).trans hexp) hconst.1.le

end RFHeisenberg.Collar
