import RFHeisenberg.FourWells
import RFHeisenberg.BlockPoincare

/-! # Recovering distance to the pinned spin on a correctly oriented block

This is the deterministic block estimate used after (T.5). It uses the
geodesic distances and the metric representative of the actual labels.
-/

namespace RFHeisenberg
open Metric Set Block
noncomputable section

theorem dist_zero_eq_abs_toReal (q : Real.Angle) : dist q 0 = |q.toReal| := by
  rw [dist_zero_right, ← Real.Angle.coe_toReal q]
  change ‖(q.toReal : Real.Angle)‖ = |(q.toReal : Real.Angle).toReal|
  rw [Real.Angle.coe_toReal]
  conv_lhs => rw [← Real.Angle.coe_toReal q]
  apply (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr
  simpa only [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    Real.Angle.abs_toReal_le_pi q

theorem nearest_well_of_close (q : Real.Angle) (hq : dist q 0 < Real.pi/4) :
    infDist q fourWells = dist q 0 := by
  rw [dist_zero_eq_abs_toReal] at hq ⊢
  have ht := abs_lt.mp hq
  have hround : round (q.toReal/(Real.pi/2)) = 0 := round_eq_zero_iff.mpr
    ⟨(le_div_iff₀ Real.pi_div_two_pos).mpr (by linarith),
      (div_lt_iff₀ Real.pi_div_two_pos).mpr (by linarith)⟩
  have h := infDist_fourWells q.toReal
  simpa [quarterResidual,hround] using h

theorem block_orientation_of_small_average {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → Real.Angle) (q : Real.Angle)
    (hq : (∑ i, dist (u i) q ^ 2) ≤ ∑ i, dist (u i) 0 ^ 2)
    (hs : (∑ i, dist (u i) 0 ^ 2) < (Fintype.card ι:ℝ)*(Real.pi/8)^2) :
    dist q 0 < Real.pi/4 := by
  have hc : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hsite (i) : dist q 0 ^ 2 ≤ 2*(dist (u i) q)^2+2*(dist (u i) 0)^2 := by
    have h := dist_triangle q (u i) 0
    rw [dist_comm q (u i)] at h
    have hh := pow_le_pow_left₀ dist_nonneg h 2
    nlinarith [sq_nonneg (dist (u i) q - dist (u i) 0)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsite i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  by_contra! hn
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi/4) hn 2
  nlinarith only [hsum,hq,hs,mul_le_mul_of_nonneg_left hsq hc.le]

theorem selected_well_block_bound {d : ℕ} {width : Fin d → ℕ} [Nonempty (Rect width)]
    (u : Rect width → Real.Angle) (q : Real.Angle)
    (hq : ∀ z : Real.Angle, (∑ i, dist (u i) q ^ 2) ≤ ∑ i, dist (u i) z ^ 2)
    (hs : (∑ i, dist (u i) 0 ^ 2) < (Fintype.card (Rect width):ℝ)*(Real.pi/8)^2)
    (L : ℕ) (hL : ∀ i, width i ≤ L) :
    (∑ i, dist (u i) 0 ^ 2) ≤ 8*(d:ℝ)*(L:ℝ)^2*(∑ j, ∑ i, edgeSq u j i) +
      2*∑ i, infDist (u i) fourWells ^ 2 := by
  have hnear := nearest_well_of_close q (block_orientation_of_small_average u q (hq 0) hs)
  have hsite (i) : dist (u i) 0 ^ 2 ≤ 8 * dist (u i) q ^ 2 + 2 * infDist (u i) fourWells ^ 2 := by
    have hdis : infDist q fourWells ≤ infDist (u i) fourWells + dist q (u i) :=
      infDist_le_infDist_add_dist
    rw [hnear, dist_comm q (u i)] at hdis
    have hb : dist (u i) 0 ≤ 2*dist (u i) q + infDist (u i) fourWells := by
      linarith only [dist_triangle (u i) q 0,hdis]
    have h := pow_le_pow_left₀ dist_nonneg hb 2
    nlinarith only [h,sq_nonneg (2*dist (u i) q - infDist (u i) fourWells)]
  have hs' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsite i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs'
  have hp := representative_poincare u q (fun y => hq (u y)) L hL
  linarith only [hs',hp]

end
end RFHeisenberg
