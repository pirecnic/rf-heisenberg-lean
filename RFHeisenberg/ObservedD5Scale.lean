import RFHeisenberg.WallContourPower

/-! At the fixed positive per-volume threshold used in the strong good-block
argument, the existing all-sizes contour error vanishes in dimension five.
The marginal scaling issue only occurs if the threshold is additionally
multiplied by λ², as in the weaker block-mean route. -/

namespace RFHeisenberg.Collar
open Chaining Filter Real

/-- Specialization of the F.2 contour tail to the threshold
τ = α w^(d-2), including the coefficient in the observed-event threshold.
In dimension five its all-sizes exponential error vanishes at the physical
wall width. -/
theorem d5_fixed_threshold_all_sizes_vanish {c α J : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hJ : 0 < J) :
    Tendsto
      (fun lam : ℝ =>
        let w := wallWidth lam
        let F := seedTubeFactor 5 (shellLayers (w:ℝ))
        let τ := α*(w:ℝ)^3
        let u := J*(c*((7:ℝ)⁻¹^5*τ)/4)
        allSizesPrefactor 5 * Real.exp
          (-(allSizesRate 5/2)*(u/(F*((J*lam)*Real.sqrt (((2*w)^5:ℕ):ℝ))))^2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let β : ℝ := c*((7:ℝ)⁻¹^5*α)/4
  have hβ : 0 < β := by dsimp [β]; positivity
  have H := wall_contour_exponential_vanish
    (d:=5) (by omega : 4≤5) hβ hJ
  apply H.congr'
  filter_upwards with lam
  dsimp [β]
  congr 4
  ring

/-- For every fixed power, the fixed-threshold all-sizes contour error is
eventually bounded by that power of the disorder ratio. This concerns only the
contour summand in the observed-event estimate. -/
theorem d5_fixed_threshold_all_sizes_le_power {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) (m : ℕ) :
    ∀ᶠ lam : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ J : ℝ, 0 < J →
      (let w := wallWidth lam
       let F := (seedTubeFactor 5 (shellLayers (w:ℝ)):ℝ)
       let τ := α*(w:ℝ)^3
       let u := J*(c*((7:ℝ)⁻¹^5*τ)/4)
       allSizesPrefactor 5 * Real.exp
         (-(allSizesRate 5/2)*(u/(F*((J*lam)*Real.sqrt (((2*w)^5:ℕ):ℝ))))^2))
      ≤ allSizesPrefactor 5*lam^m := by
  let β : ℝ := c*((7:ℝ)⁻¹^5*α)/4
  have hβ : 0 < β := by dsimp [β]; positivity
  filter_upwards [wall_contour_exponential_le_power (d:=5) (by decide) hβ m] with l hl
  intro J hJ
  apply le_trans _ (hl J hJ)
  apply le_of_eq
  dsimp [β]
  congr 4
  ring

/-- Taking moment order six times the requested tail exponent pays for the
tube entropy in the first summand. The cube root is the size of one mark
in the manuscript's moment estimate. The result is uniform in the coupling. -/
theorem wall_seed_cube_root_power_le (d j : ℕ) :
    ∀ᶠ lam : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ((seedTubeFactor d (shellLayers (wallWidth lam)) : ℝ) *
        lam ^ (1 / 3 : ℝ)) ^ (6 * j) ≤ lam ^ j := by
  have ht := wall_seed_factor_vanish d (by norm_num : (0:ℝ) < 1/6)
  have hsmall := ht.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  filter_upwards [hsmall, self_mem_nhdsWithin] with lam h hl
  have hpos : 0 < lam := hl
  let F : ℝ := seedTubeFactor d (shellLayers (wallWidth lam))
  let a : ℝ := lam ^ (1/6 : ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hpos.le _
  have hf : F*a < 1 := h
  have ha2 : lam ^ (1/3 : ℝ) = a*a := by
    rw [show (1/3 : ℝ) = 1/6 + 1/6 by norm_num, Real.rpow_add hpos]
  have hbase : F*lam^(1/3 : ℝ) ≤ a := by
    rw [ha2, ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right hf.le ha
  have ha6 : a^6 = lam := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num
  change (F * lam ^ (1/3 : ℝ)) ^ (6*j) ≤ _
  calc
    _ ≤ a^(6*j) := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hpos.le _)) hbase _
    _ = lam^j := by rw [pow_mul, ha6]

end RFHeisenberg.Collar
