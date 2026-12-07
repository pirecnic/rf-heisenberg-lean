import RFHeisenberg.WallBlockCharges

/-! The range-dependent variance bound for the fourth-order coefficient
at the precise read radius of the manuscript. The logarithm in the ceiling
is retained. The normalized variance gains one power already for d = 5. -/
namespace RFHeisenberg.Collar
open Real Filter Set Wall
open scoped Topology
noncomputable section

theorem eventual_quartic_read_ratio :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (4*((wallReadRadius t:ℝ)+1)+1) ≤
      (wallWidth t:ℝ)*t^(1/5:ℝ) := by
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/20)
  have hpow : Tendsto (fun t : ℝ => t^(9/5:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun t : ℝ => t^(9/5:ℝ)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(9/5:ℝ))) :=
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤9/5)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_rpow (by norm_num : (9/5:ℝ)≠0)] using hp
  have hsum : Tendsto (fun t : ℝ => -4096*(log t*t^(1/20:ℝ))+9*t^(9/5:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlog.const_mul (-4096:ℝ)).add (hpow.const_mul 9)
  filter_upwards [hsum.eventually_lt_const zero_lt_one,self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t h ht hu
  have ht' : 0<t := ht
  have hμ : 0<wallMass t := rpow_pos_of_pos ht' _
  have hl : 0≤log t⁻¹ := by rw [log_inv];exact neg_nonneg.mpr (log_nonpos ht'.le hu.2.le)
  have hceil : (wallReadRadius t:ℝ) ≤ 1024*log t⁻¹/wallMass t+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hτ := rpow_pos_of_pos ht' (9/5:ℝ)
  have hid : t^(9/5:ℝ) = wallMass t*t^(1/20:ℝ) := by rw [wallMass,←rpow_add ht'];norm_num
  have hrad : ((4*((wallReadRadius t:ℝ)+1)+1)*t^(9/5:ℝ)) ≤ 1 := by
    have H := mul_le_mul_of_nonneg_right hceil hτ.le
    have he : (1024*log t⁻¹/wallMass t+1)*t^(9/5:ℝ) =
        -1024*(log t*t^(1/20:ℝ))+t^(9/5:ℝ) := by
      rw [add_mul,one_mul,log_inv]
      congr 1
      rw [hid];field_simp
    rw [he] at H
    linarith only [H,h]
  have hw : 1≤(wallWidth t:ℝ)*t^2 := by
    have hw' : t⁻¹^2 ≤ (wallWidth t:ℝ) := Nat.le_ceil _
    exact (show (1:ℝ)=t⁻¹^2*t^2 by field_simp).le.trans (mul_le_mul_of_nonneg_right hw' (sq_nonneg _))
  apply (le_of_mul_le_mul_right (a:=t^(9/5:ℝ)) _ hτ)
  rw [mul_assoc,←rpow_add ht',show (1/5:ℝ)+9/5=2 by norm_num,rpow_two]
  exact hrad.trans hw

/-- In the fourth-order centered polynomial bound, the squared factor is
the block site count times the size of a dependence neighborhood. -/
theorem wall_quartic_variance_scale (d : ℕ) (hd : 5≤d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {N : ℕ} (P : Finset (Site d N)),
      (P.card:ℝ)≤(2*(wallWidth t:ℝ))^d →
      t^8*((P.card:ℝ)*(4*((wallReadRadius t:ℝ)+1)+1)^d) ≤
        (16*2^d*t)*((wallWidth t:ℝ)^(d-2))^2 := by
  filter_upwards [eventual_quartic_read_ratio,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)]
    with t H ht
  intro N P hP
  let w : ℝ := wallWidth t
  let r : ℝ := wallReadRadius t
  have hw : 0≤w := Nat.cast_nonneg _
  have hr : 0≤r := Nat.cast_nonneg _
  have hD : 0≤t^(1/5:ℝ) := rpow_nonneg ht.1.le _
  have hpow : (t^(1/5:ℝ))^d ≤ t := by
    have h1 : t^(1/5:ℝ)≤1 := rpow_le_one ht.1.le ht.2.le (by norm_num)
    apply (pow_le_pow_of_le_one hD h1 hd).trans_eq
    rw [←rpow_mul_natCast ht.1.le];norm_num
  have hrad := pow_le_pow_left₀ (by positivity : 0≤4*(r+1)+1) H d
  have hsize := mul_le_mul hP hrad (by positivity) (by positivity)
  have hwt : t^2*w≤2 := by simpa [w,wallWidth] using (ceiling_wall_scale ht.1 ht.2.le).2
  have h4 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hw) hwt 4
  have he : w^d=w^(d-2)*w^2 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  calc
    _ ≤ t^8*((2*w)^d*(w*t^(1/5:ℝ))^d) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = (2^d*(w^(d-2))^2)*(t^2*w)^4*(t^(1/5:ℝ))^d := by rw [mul_pow,mul_pow,he];ring
    _ ≤ (2^d*(w^(d-2))^2)*(2:ℝ)^4*t := by gcongr
    _ = _ := by ring

end
end RFHeisenberg.Collar
