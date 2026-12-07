import RFHeisenberg.ObservedMarkRotation

/-! Conversion of the actual integer moments to the precise Lp norm needed
for the observed probability, retaining the positive power of weak disorder. -/
namespace RFHeisenberg.Collar
open MeasureTheory Real
open scoped ENNReal
noncomputable section

/-- With the integral of the indicated nonnegative power finite, a moment
bound of order `12*p` yields the required Lp bound on the twelfth power. -/
theorem mark_power_eLpNorm_of_moment {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (f : Ω → ℝ) (hf : ∀ x,0≤f x) (p : ℕ) (hp : 0<p) {B : ℝ} (hB : 0≤B)
    (hi : Integrable (fun x => f x^(12*p)) ν) (hm : (∫ x, f x^(12*p) ∂ν)≤B^(12*p)) :
    eLpNorm (fun x => f x^12) (ENNReal.ofReal (p:ℝ)) ν ≤ ENNReal.ofReal (B^12) := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hpR.le]
  have hn (x) : ‖f x^12‖ₑ^(p:ℝ)=ENNReal.ofReal (f x^(12*p)) := by
    rw [Real.enorm_eq_ofReal (pow_nonneg (hf x) _),ENNReal.rpow_natCast, pow_mul,ENNReal.ofReal_pow (pow_nonneg (hf x) _)]
  simp only [hn,←ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => pow_nonneg (hf x) (12*p))]
  apply (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hm) (by positivity : (0:ℝ)≤1/p)).trans_eq
  rw [pow_mul,ENNReal.ofReal_pow (pow_nonneg hB _),←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  simp [hpR.ne']

/-- Applying the finite envelope of coarse signed permutations only changes
the constant. The moment exponent `12p` pays `t⁶`, hence also `t⁴`. -/
theorem rotated_mark_twelfth_moment {d N w : ℕ} (hw : 0<w) (hN : w≤N) (k p : ℕ) (hp : 0<p)
    (f : Seed.Cell d → Field d N → ℝ) (hf : ∀ v, Measurable (f v)) (hf₀ : ∀ v g,0≤f v g)
    {B t : ℝ} (hB : 0≤B) (ht : 0<t) (ht₁ : t≤1)
    (hi : ∀ v, Integrable (fun g => f v g^(12*p)) (squareFieldLaw (Site d N) 1))
    (hm : ∀ v, (∫ g, f v g^(12*p) ∂squareFieldLaw (Site d N) 1)≤(B*t^(1/2:ℝ))^(12*p)) :
    ∀ v, eLpNorm (fun g => (rotatedMarkEnvelope hw hN k f v g)^12) (ENNReal.ofReal (p:ℝ))
      (squareFieldLaw (Site d N) 1) ≤ ENNReal.ofReal ((8^( (2*k+1)^d )*B^12)*t^4) := by
  intro v
  have hpn : (1:ℝ)≤p := by exact_mod_cast hp
  have hpn' : 1≤ENNReal.ofReal (p:ℝ) := by exact_mod_cast (ENNReal.ofReal_le_ofReal hpn)
  have hpow : (t^(1/2:ℝ))^12=t^6 := by
    rw [←Real.rpow_mul_natCast ht.le]
    norm_num
  have hc : (0:ℝ)≤B*t^(1/2:ℝ) := mul_nonneg hB (Real.rpow_nonneg ht.le _)
  apply (rotatedMarkEnvelope_moment hw hN k f hf hf₀ v (by norm_num : (0:ℝ)<1) 12 hpn').trans
  apply (mul_le_mul_left' (mark_power_eLpNorm_of_moment _ _ (hf₀ v) p hp hc (hi v) (hm v)) _).trans
  rw [mul_pow,hpow,ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hB _)),
    ENNReal.ofReal_mul (by positivity : (0:ℝ)≤8^((2*k+1)^d)),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤8),
    ENNReal.ofReal_mul (pow_nonneg hB _),ENNReal.ofReal_ofNat]
  simp only [←mul_assoc]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one ht.le ht₁ (by decide : 4≤6))) _

end
end RFHeisenberg.Collar
