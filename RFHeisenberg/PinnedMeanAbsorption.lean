import RFHeisenberg.PinnedBlockMean
import RFHeisenberg.PhysicalAngleTransfer
import RFHeisenberg.Closure

/-! The energy comparison against zero corrected labels and the final
absorption. This version completes the square on each sample before
integration. Its error terms are common to all minimizers of that sample. -/

namespace RFHeisenberg.Wall
open MeasureTheory Set Metric
noncomputable section
variable {d N : ℕ}

def siteMean (f : Site d N → ℝ) := (∑ x, f x) / (N:ℝ)^d

theorem siteMean_mono {f h : Site d N → ℝ} (hle : ∀ x, f x ≤ h x) :
    siteMean f ≤ siteMean h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hle i)) (by positivity)

theorem siteMean_young (a : Config d N) (M : Site d N → ℝ) (K lam : ℝ) :
    K*lam*siteMean (fun x => M x * dist (a x) 0) ≤
      (meanSquaredAngle a + (K*lam)^2*siteMean (fun x => (M x)^2))/2 := by
  have h := siteMean_mono (fun x => (show 2*(K*lam)*(M x * dist (a x) 0) ≤
      dist (a x) 0 ^ 2 + (K*lam)^2 * M x ^ 2 by
    nlinarith only [sq_nonneg (dist (a x) 0 - K*lam*M x)]))
  unfold siteMean meanSquaredAngle at *
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_div_assoc] at h
  rw [add_div] at h
  simp only [mul_div_assoc] at h
  linarith

/-- The deterministic comparison needed at (T.5) is the one *before*
Cauchy--Schwarz. Here it is combined with the actual block tiling. -/
theorem sample_mean_absorption {lam : ℝ} (hp : 0 < lam) (hs : lam ≤ 1)
    (hN : wallWidth lam ≤ N) (a : Config d N) (M : Site d N → ℝ) (R : ℝ)
    (bad : Cell d N (wallWidth lam) → Prop) [DecidablePred bad]
    (hgood : ∀ j, ¬bad j → (∑ k : Shape j, dist (a (embed j k)) 0 ^ 2) <
      blockVolume j * (Real.pi/8)^2)
    (henergy : correctedEnergyDensity a lam ≤
      lam^5*siteMean (fun x => M x*dist (a x) 0) + R) :
    let K := 128*(d:ℝ)+2
    meanSquaredAngle a ≤
      (K*lam)^2*siteMean (fun x => M x^2) + (2*K/lam^4)*R +
      2*Real.pi^2*exceptionalFraction bad := by
  let K := 128*(d:ℝ)+2
  let F := exceptionalFraction bad
  let L := siteMean (fun x => M x*dist (a x) 0)
  have hc := scaled_mean_angle_from_blocks hp hs hN a bad hgood
  have he := mul_le_mul_of_nonneg_left henergy (show 0 ≤ K by dsimp [K]; positivity)
  change lam^4 * meanSquaredAngle a ≤ K*correctedEnergyDensity a lam + lam^4*Real.pi^2*F at hc
  change K * correctedEnergyDensity a lam ≤ K*(lam^5*L+R) at he
  have hbefore : meanSquaredAngle a ≤ K*lam*L + K*R/lam^4 + Real.pi^2*F := by
    apply le_of_mul_le_mul_left (a := lam^4) _ (pow_pos hp 4)
    calc
      lam^4 * meanSquaredAngle a ≤ K*(lam^5*L+R) + lam^4*Real.pi^2*F := hc.trans (add_le_add_right he _)
      _ = _ := by field_simp
  have hy := siteMean_young a M K lam
  change K*lam*L ≤ _ at hy
  dsimp only
  change meanSquaredAngle a ≤ (K*lam)^2*_ + (2*K/lam^4)*R + 2*Real.pi^2*F
  rw [show (2*K/lam^4)*R = 2*(K*R/lam^4) by ring]
  linarith only [hy,hbefore]

theorem integral_siteMean_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hN : 0 < N) (f : Site d N → Ω → ℝ) (hi : ∀ x, Integrable (f x) μ)
    {b : ℝ} (hb : ∀ x, (∫ g, f x g ∂μ) ≤ b) :
    (∫ g, siteMean (fun x => f x g) ∂μ) ≤ b := by
  unfold siteMean
  rw [integral_div, integral_finset_sum _ (fun i _ => hi i),
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hN) d)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hb x)
  simpa [Site, nsmul_eq_mul, mul_comm b] using hh

end
end RFHeisenberg.Wall
