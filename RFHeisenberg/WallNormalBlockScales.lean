import RFHeisenberg.PhysicalNormalBlockBounds

/-! Volume normalization for the actual potential and squared flux allowances
in NF.8 at the wall mass and the wall read radius. -/
namespace RFHeisenberg
open Real MeasureTheory
noncomputable section

theorem wall_local_error_scales {t : ℝ} (ht : 0<t) (ht₁ : t≤1) (N : ℕ) :
    siteTorqueErrorScale N (wallReadRadius t) (wallMass t) t≤3*t^(9/2:ℝ) ∧
    localFluxScale (wallMass t) t (wallReadRadius t)≤4*t^3 := by
  have ht₄ : t^4≤t := by simpa only [pow_one] using pow_le_pow_of_le_one ht.le ht₁ (show 1≤4 by decide)
  have ht₅ : t^5≤t^(9/2:ℝ) := by
    rw [←rpow_natCast t 5];apply rpow_le_rpow_of_exponent_ge ht ht₁;norm_num
  have hm : wallMass t≤t := by
    conv_rhs => rw [←Real.rpow_one t]
    exact rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : (1:ℝ)≤7/4)
  have hp : t*(wallMass t)^2=t^(9/2:ℝ) := by
    rw [←rpow_natCast (wallMass t) 2,wallMass,←rpow_mul ht.le]
    conv_lhs => lhs;rw [←rpow_one t]
    rw [←rpow_add ht];norm_num
  have hloc := wall_read_response_exponential ht
  rw [show -(wallMass t/256)*(wallReadRadius t:ℝ) = -(wallMass t/256*(wallReadRadius t:ℝ)) by ring] at hloc
  have hE : t*exp (-(wallMass t/256*(wallReadRadius t:ℝ))) ≤ t^5 := by
    simpa [pow_succ t 4,mul_comm] using mul_le_mul_of_nonneg_left hloc ht.le
  have hE' := (wall_read_exponential ht).trans ht₄
  have h₃ : t^5≤t^3 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add hm hE') (sq_nonneg t)
  constructor
  · unfold siteTorqueErrorScale
    rw [hp]
    split <;> linarith only [hE,ht₅,rpow_nonneg ht.le (9/2:ℝ)]
  · unfold localFluxScale
    nlinarith only [h₄,hE,h₃]

/-- For a nonnegative continuous sample envelope, normalization costs exactly
the density of the assigned indices relative to the wall-energy denominator. -/
theorem wall_sum_moment {d N : ℕ} {ι : Type*} [Fintype ι] (I : Finset ι) (p : ℕ) (hp : 0<p)
    (X : ι → Field d N → ℝ) (hc : ∀ j, Continuous (X j)) (h₀ : ∀ j g, 0≤X j g)
    {b : ℝ} (hb : 0≤b) (hB : ∀ j, (∫ g, (X j g)^p ∂squareFieldLaw (Site d N) 1)≤b^p)
    {z w K t : ℝ} (hz : 0≤z) (hw : 0<w) (hK : 0≤K) (ht : 0<t)
    (hwidth : t^2*w≤2) (hcount : (I.card:ℝ)≤K*w^d) (hd : 2≤d) :
    (∫ g, ((∑ j∈I, z*X j g)/w^(d-2))^p ∂squareFieldLaw (Site d N) 1)
      ≤ (4*K*b*z/t^4)^p := by
  let ν := squareFieldLaw (Site d N) 1
  have H := moment_sum_le ν p hp (fun j : I => X j.val) (fun _ => b)
    (fun _ => hb) (fun j g => h₀ j.val g)
    (fun j => integrable_continuous_square (by norm_num) ((hc j.val).pow p)) (fun j => hB j.val)
  have he (g : Field d N) : (∑ j : I, X j.val g)=∑ j∈I, X j g := Finset.sum_coe_sort I (fun j => X j g)
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at H
  have hfac : z*(I.card*b)/w^(d-2)≤4*K*b*z/t^4 := by
    have hz₁ := mul_le_mul_of_nonneg_right hcount (mul_nonneg hb (mul_nonneg hz (pow_nonneg ht.le 4)))
    have hw₂ := pow_le_pow_left₀ (mul_nonneg (sq_nonneg t) hw.le) hwidth 2
    have hw₃ := mul_le_mul_of_nonneg_left hw₂ (mul_nonneg (pow_nonneg hw.le (d-2))
      (mul_nonneg hK (mul_nonneg hb hz)))
    have hwD : w^d=w^(d-2)*w^2 := by rw [←pow_add];congr 1;omega
    rw [hwD] at hz₁
    rw [div_le_div_iff₀ (pow_pos hw _) (pow_pos ht 4)]
    nlinarith only [hz₁,hw₃]
  simp only [←Finset.mul_sum,mul_pow,div_pow,integral_div,integral_const_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (pow_nonneg hz p)) (by positivity)).trans
  rw [←mul_pow,←div_pow]
  simpa only [mul_pow,div_pow] using pow_le_pow_left₀ (by positivity) hfac p

end
end RFHeisenberg
