import RFHeisenberg.AngularChange
import RFHeisenberg.EnergyUnits

/-! # Passing from corrected to physical angles on every ground state

The same sitewise displacement majorant is used for all minimizers of a
given sample. Taking the maximum therefore requires no measurable choice
of a corrected minimizer.
-/

namespace RFHeisenberg
noncomputable section
variable {d N : ℕ}

theorem checked_change_displacement (v : ℝ → ℝ) (δ : ℝ) (q : Real.Angle) {b : ℝ}
    (hb : ∀ x, |v x| ≤ b) : dist (checkedAngularChange v δ q) q ≤ b := by
  classical
  unfold checkedAngularChange
  split_ifs
  · rw [dist_eq_norm]
    simp only [angularChange,add_sub_cancel_left]
    apply le_trans _ (hb q.toReal)
    exact QuotientAddGroup.norm_mk_le_norm
  · simpa using (abs_nonneg (v 0)).trans (hb 0)

theorem meanSquaredAngle_change (T : Site d N → Real.Angle → Real.Angle)
    (b : Site d N → ℝ) (hb : ∀ x s, dist (T x s) s ≤ b x) (a : Config d N) :
    meanSquaredAngle (fun x => T x (a x)) ≤
      2*meanSquaredAngle a + 2*(∑ x, (b x)^2)/(N:ℝ)^d := by
  have h (x) : (dist (T x (a x)) 0)^2 ≤ 2*(dist (a x) 0)^2+2*(b x)^2 := by
    have hδ := hb x (a x)
    have hlim := (dist_triangle (T x (a x)) (a x) 0).trans (add_le_add_right hδ _)
    have hsq := pow_le_pow_left₀ dist_nonneg hlim 2
    nlinarith only [hsq,sq_nonneg (b x-dist (a x) 0)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  unfold meanSquaredAngle
  calc _ ≤ (2*(∑ x, (dist (a x) 0)^2)+2*(∑ x, (b x)^2))/(N:ℝ)^d :=
         div_le_div_of_nonneg_right hs (by positivity)
       _ = _ := by ring

theorem groundMax_checked_change (J : ℝ) (g : Field d N) (δ : ℝ) (v : Site d N → ℝ → ℝ)
    (b : Site d N → ℝ) (hb : ∀ x s, |v x s| ≤ b x) {X : ℝ}
    (hcorrected : ∀ U : Config d N, IsGroundState J g U →
      ∃ a : Config d N, (∀ x, U x = checkedAngularChange (v x) δ (a x)) ∧ meanSquaredAngle a ≤ X) :
    groundMax J g ≤ 2*X + 2*(∑ x, (b x)^2)/(N:ℝ)^d := by
  obtain ⟨U,hU,hmax,_⟩ := exists_worstGroundState J g
  obtain ⟨a,hrep,hmean⟩ := hcorrected U hU
  rw [← hmax,funext hrep]
  exact (meanSquaredAngle_change _ b (fun x s => checked_change_displacement (v x) δ s (hb x)) a).trans
    (by linarith only [hmean])

end
end RFHeisenberg
