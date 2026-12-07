import RFHeisenberg.LocalizedBondCharge
import RFHeisenberg.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Choosing the mass and read radius at the physical wall width -/
namespace RFHeisenberg
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section

def wallMass (t : ℝ) : ℝ := t^(7/4:ℝ)

def wallReadRadius (t : ℝ) : ℕ := ⌈1024*log t⁻¹/wallMass t⌉₊

theorem wall_mass_window {t : ℝ} (ht : 0<t) (ht₁ : t≤1) {N : ℕ}
    (hN : wallWidth t≤N) :
    0<wallMass t ∧ wallMass t≤1 ∧ 1≤wallMass t*N := by
  have hm : 0<wallMass t := rpow_pos_of_pos ht _
  have hm₁ : wallMass t≤1 := rpow_le_one ht.le ht₁ (by norm_num)
  have ht₂ : t^2≤wallMass t := by
    calc
      t^2 = t^(2:ℝ) := (rpow_natCast t 2).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  have hw : (t^2)⁻¹≤(N:ℝ) := by
    rw [← inv_pow]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  refine ⟨hm,hm₁,?_⟩
  calc
    1 = t^2*(t^2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
    _ ≤ wallMass t*N := mul_le_mul ht₂ hw (by positivity) hm.le

theorem wall_read_response_exponential {t : ℝ} (ht : 0<t) :
    exp (-(wallMass t/256)*wallReadRadius t) ≤ t^4 := by
  have hm : 0<wallMass t := rpow_pos_of_pos ht _
  have hceil : 1024*log t⁻¹/wallMass t ≤ wallReadRadius t := Nat.le_ceil _
  have h := (div_le_iff₀ hm).mp hceil
  rw [log_inv] at h
  have H : -(wallMass t/256)*wallReadRadius t ≤ (4:ℕ)*log t := by
    push_cast
    linarith only [h]
  calc
    _ ≤ exp ((4:ℕ)*log t) := exp_le_exp.mpr H
    _ = t^4 := by rw [exp_nat_mul,exp_log ht]

theorem wall_read_exponential {t : ℝ} (ht : 0<t) :
    exp (-(wallMass t/64)*wallReadRadius t) ≤ t^4 := by
  apply le_trans _ (wall_read_response_exponential ht)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hm : 0<wallMass t := rpow_pos_of_pos ht _
  linarith only [hm]

/-- For all sufficiently small positive disorder, ten read radii fit
strictly inside one wall block. The rounding increments are included. -/
theorem wall_read_radius_fits :
    ∃ t₀ : ℝ, 0<t₀ ∧ t₀≤1 ∧ ∀ {t : ℝ}, 0<t → t≤t₀ →
      10*wallReadRadius t < wallWidth t := by
  have hl := tendsto_log_mul_rpow_nhdsGT_zero (show 0<(1/4:ℝ) by norm_num)
  have hsq : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 ((0:ℝ)^2)) :=
      continuousWithinAt_id.pow 2
    simpa using h
  have hs : Tendsto (fun t : ℝ => -1024*(log t*t^(1/4:ℝ))+t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hl.const_mul (-1024:ℝ)).add hsq)
  have hh := hs.eventually_lt_const (show (0:ℝ)<1/10 by norm_num)
  obtain ⟨T,hT,hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  refine ⟨min T 1,lt_min hT zero_lt_one,min_le_right _ _,?_⟩
  intro t ht ht₀
  have ht₁ : t≤1 := ht₀.trans (min_le_right _ _)
  have hbound : -1024*(log t*t^(1/4:ℝ))+t^2 < 1/10 := hI ⟨ht,ht₀.trans (min_le_left _ _)⟩
  have hm : 0<wallMass t := rpow_pos_of_pos ht _
  have hmul : t^2 = wallMass t*t^(1/4:ℝ) := by
    rw [wallMass,← rpow_add ht,show (7/4:ℝ)+1/4=2 by norm_num]
    exact (rpow_natCast t 2).symm
  have hlog : 0≤log t⁻¹ := by rw [log_inv];exact neg_nonneg.mpr (log_nonpos ht.le ht₁)
  have hceil : (wallReadRadius t:ℝ)<1024*log t⁻¹/wallMass t+1 := Nat.ceil_lt_add_one (by positivity)
  have hprod := mul_lt_mul_of_pos_right hceil (sq_pos_of_pos ht)
  have hid : (1024*log t⁻¹/wallMass t+1)*t^2 = -1024*(log t*t^(1/4:ℝ))+t^2 := by
    rw [add_mul,one_mul,log_inv]
    congr 1
    conv_lhs => rw [hmul]
    field_simp
  rw [hid] at hprod
  have hreal : 10*(wallReadRadius t:ℝ) < (t^2)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (sq_pos_of_pos ht)]
    linarith only [hprod.trans hbound]
  have hw : (t^2)⁻¹≤(wallWidth t:ℝ) := by rw [← inv_pow];exact Nat.le_ceil _
  exact_mod_cast hreal.trans_le hw

theorem wall_second_bond_charge_moment (d : ℕ) (hd : 5≤d) (p : ℕ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {t : ℝ}, 0<t → t≤1 → wallWidth t≤N →
      ∀ (P : Finset (Site d N)), (P.card:ℝ) ≤ (2*(wallWidth t:ℝ))^d →
      (∫ g, ((∑ e ∈ edgeSlotsBasedIn P, squareBondCharge (wallMass t) t (wallReadRadius t) e g)/
        (wallWidth t:ℝ)^(d-2))^p ∂squareFieldLaw (Site d N) 1) ≤ (C*t^(7/2:ℝ))^p := by
  obtain ⟨a,ha,hA⟩ := normalized_edgeSlotsBasedIn_moment d hd p hp
  refine ⟨4*a,by positivity,?_⟩
  intro N t ht ht₁ hN P hP
  obtain ⟨hm,hm₁,hmN⟩ := wall_mass_window ht ht₁ hN
  have hw : ⌈(t^2)⁻¹⌉₊ = wallWidth t := by simp [wallWidth]
  have H := hA hm hm₁ hmN ht ht₁ P (wallReadRadius t)
  simp only [hw] at H
  apply (H hP).trans
  have ht₄ : t^4 ≤ wallMass t := by
    calc t^4 = t^(4:ℝ) := (rpow_natCast t 4).symm
         _ ≤ _ := rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  have h := (wall_read_exponential ht).trans ht₄
  have hs := pow_le_pow_left₀ (add_nonneg hm.le (exp_pos _).le) (add_le_add_left h (wallMass t)) 2
  have hid : (wallMass t)^2 = t^(7/2:ℝ) := by
    rw [← rpow_natCast (wallMass t) 2,wallMass,← rpow_mul ht.le]
    norm_num
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ a*(wallMass t+wallMass t)^2 := mul_le_mul_of_nonneg_left hs ha.le
    _ = _ := by rw [← hid];ring

end
end RFHeisenberg
