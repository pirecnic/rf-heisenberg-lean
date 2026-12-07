import RFHeisenberg.PhysicalNormalBlockBounds
import RFHeisenberg.TouchingRectangleCost

/-! Uniform equivalence between the clean part of each assigned wall-block
energy and the manuscript's rectCost. -/
namespace RFHeisenberg.Collar
open Real Metric Wall KilledWalk
noncomputable section

private theorem wall_well_constants (d : ℕ) (hd : 5≤d) :
    ∃ lo hi : ℝ, 0<lo ∧ 0≤hi ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0<t → t≤1 →
      ∀ (x : Site d N) (q : Real.Angle),
      lo*(wallWidth t:ℝ)⁻¹^2*(infDist q fourWells)^2 ≤
        axisPotential (t^4*massiveFourthCoefficient d N (μ^2) x) q.toReal ∧
      axisPotential (t^4*massiveFourthCoefficient d N (μ^2) x) q.toReal ≤
        hi*(wallWidth t:ℝ)⁻¹^2*(infDist q fourWells)^2 := by
  obtain ⟨B,hB,HB⟩ := physical_mean_fourth_uniform d hd
  let b : ℝ := 1/(60*(2*(d:ℝ)+1)^3)
  let c : ℝ := (b/4)*(32/π^2)
  refine ⟨c,8*B,by dsimp [c,b];positivity,by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ x q
  have hlo : b≤massiveFourthCoefficient d N (μ^2) x := by
    apply le_trans _ (physical_coefficient_QS2 hd (sq_nonneg μ) x)
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    exact pow_le_one₀ hm.le hμ
  have hhi : massiveFourthCoefficient d N (μ^2) x≤B := by
    have H := HB hm hμ hN x (π/8)
    have H' : meanFourthTorque μ (π/8) x=massiveFourthCoefficient d N (μ^2) x*sin (4*(π/8)) :=
      mean_fourth_torque (by omega) μ (π/8) x
    rw [H',show 4*(π/8)=π/2 by ring,sin_pi_div_two,mul_one] at H
    exact (le_abs_self _).trans H
  let w : ℝ := wallWidth t
  have hwt : 1≤w*t^2 := by
    have hh : t⁻¹^2≤w := Nat.le_ceil _
    calc
      1=t⁻¹^2*t^2 := by field_simp
      _≤_ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hw₂ : t^2*w≤2 := by simpa [w,wallWidth] using (ceiling_wall_scale ht ht₁).2
  have hw : 0<w := by
    change 0<(wallWidth t:ℝ);exact_mod_cast (wallWidth_bounds ht ht₁).1
  have hlow₄ : w⁻¹^2≤t^4 := by
    have h : w⁻¹≤t^2 := (inv_le_iff_one_le_mul₀ hw).mpr (by simpa only [mul_comm] using hwt)
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hw.le) h 2).trans_eq (by ring)
  have hhigh₄ : t^4≤4*w⁻¹^2 := by
    have h : t^2≤2/w := (le_div_iff₀ hw).mpr hw₂
    calc
      t^4 = (t^2)^2 := by ring
      _ ≤ (2/w)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
      _ = _ := by ring
  obtain ⟨h₁,h₂⟩ := fourfold_potential_bounds q.toReal
  rw [Real.Angle.coe_toReal] at h₁ h₂
  let D := (infDist q fourWells)^2
  have hD : 0≤D := sq_nonneg _
  have hcoef : b*w⁻¹^2 ≤ t^4*massiveFourthCoefficient d N (μ^2) x :=
    (mul_le_mul hlo hlow₄ (sq_nonneg _) ((by positivity : 0<b).le.trans hlo)).trans_eq (mul_comm ..)
  have hup : t^4*massiveFourthCoefficient d N (μ^2) x ≤ 4*w⁻¹^2*B :=
    mul_le_mul hhigh₄ hhi ((by positivity : 0<b).le.trans hlo) (by positivity)
  unfold axisPotential
  constructor
  · calc
      c*w⁻¹^2*D = (b*w⁻¹^2)/4*((32/π^2)*D) := by dsimp [c];ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hcoef (by norm_num)) h₁ (by positivity)
        (by have := (by positivity : 0<b).le.trans hlo;positivity)
  · calc
      _ ≤ (4*w⁻¹^2*B)/4*(8*D) := mul_le_mul (div_le_div_of_nonneg_right hup (by norm_num)) h₂
          (by linarith only [cos_le_one (4*q.toReal)]) (by positivity)
      _ = _ := by ring

theorem wall_block_clean_bounds (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0≤δ) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
    ∀ (ht : 0<t) (ht₁ : t≤1) (hN : wallWidth t≤N) (a : Config d N) (j : Seed.Cell d),
      let hw : 0<wallWidth t := (wallWidth_bounds ht ht₁).1
      let owner := rectangularOwner (d:=d) hw hN
      let V := ∑ x ∈ blockSites owner j, axisPotential (t^4*massiveFourthCoefficient d N (μ^2) x) (a x).toReal
      let G := ∑ e ∈ blockSlots owner j, (Seed.labelBond a e)^2
      c*rectCost a hw hN j ≤ G/(2*π^2)+V ∧
        (1/2+5*δ+1/(2*π^2))*G+V ≤ C*rectCost a hw hN j := by
  obtain ⟨lo,hi,hlo,hhi,H⟩ := wall_well_constants d hd
  let c := min (1/(2*π^2)) lo
  let C := max (1/2+5*δ+1/(2*π^2)) hi
  refine ⟨c,C,lt_min (by positivity) hlo,hhi.trans (le_max_right ..),?_⟩
  intro N μ t hm hμ hNμ ht ht₁ hN a j hw owner V G
  let D := (wallWidth t:ℝ)⁻¹^2*∑ x ∈ blockSites owner j, (infDist (a x) fourWells)^2
  have hD : 0≤D := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hG : 0≤G := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : rectCost a hw hN j=G+D := by simp only [rectCost,Seed.labelCost,G,D,blockSites,blockSlots,Finset.sum_filter,owner]
  have hl := Finset.sum_le_sum (s:=blockSites owner j) fun x _ => (H hm hμ hNμ ht ht₁ x (a x)).1
  have hh := Finset.sum_le_sum (s:=blockSites owner j) fun x _ => (H hm hμ hNμ ht ht₁ x (a x)).2
  simp only [←Finset.mul_sum,mul_assoc] at hl hh
  change lo*D≤V at hl
  change V≤hi*D at hh
  rw [he,mul_add,mul_add]
  constructor
  · apply add_le_add _ ((mul_le_mul_of_nonneg_right (min_le_right ..) hD).trans hl)
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) hG).trans_eq (by ring)
  · exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hG)
      (hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hD))

end
end RFHeisenberg.Collar
