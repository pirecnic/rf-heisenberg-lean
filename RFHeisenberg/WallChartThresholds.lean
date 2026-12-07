import RFHeisenberg.TwoChartMeanComparison

/-! One choice of the two chart tolerances and of the observed energy
threshold, independent of the disorder strength and the physical box. -/
namespace RFHeisenberg.Collar
open Real
noncomputable section

theorem wall_chart_thresholds (d : ℕ) :
    ∃ δ κ : ℝ, 0<δ ∧ δ<1 ∧ 5*δ≤1/π^2 ∧
      0<κ ∧ κ≤axisThreshold d ∧
      2*((32*(d:ℝ)+2)*κ)+2*(δ+δ)^2≤(π/8)^2 := by
  let δ := min (1/2:ℝ) (min (1/(5*π^2)) (π/64))
  let κ := goodBlockThreshold d/4
  have hd : 0<δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₁ : δ≤1/2 := min_le_left ..
  have hδ₂ : δ≤1/(5*π^2) := (min_le_right ..).trans (min_le_left ..)
  have hδ₃ : δ≤π/64 := (min_le_right ..).trans (min_le_right ..)
  have hκ : 0<κ := div_pos (goodBlockThreshold_pos d) (by norm_num)
  have hk₀ := goodBlockThreshold_pos d
  have hk₁ := (le_div_iff₀ (by positivity : 0<32*(d:ℝ)+2)).mp (goodBlockThreshold_le_mean d)
  refine ⟨δ,κ,hd,by linarith,?_,hκ,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left hδ₂ (by norm_num : (0:ℝ)≤5)).trans_eq
    field_simp
  · exact (show κ≤goodBlockThreshold d by dsimp [κ];linarith).trans (goodBlockThreshold_le_axis d)
  · dsimp only [κ]
    have hsq := pow_le_pow_left₀ hd.le hδ₃ 2
    nlinarith only [hsq,hk₁,sq_nonneg π]

end
end RFHeisenberg.Collar
