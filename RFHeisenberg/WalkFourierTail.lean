import RFHeisenberg.WalkFourier
import RFHeisenberg.ReturnSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-! An explicit five-dimensional Gaussian bound on the return moment (QS.1). -/

namespace RFHeisenberg.KilledWalk
open MeasureTheory Set Real
noncomputable section
attribute [local instance] Real.fact_zero_lt_one

private def angleCos (θ : UnitAddCircle) := (fourier 1 θ).re
private def angleKernel (a : ℝ) (θ : UnitAddCircle) := exp (-a*(1-angleCos θ))

private theorem angleCos_coe (x : ℝ) : angleCos (x:UnitAddCircle) = cos (2*π*x) := by
  rw [angleCos,fourier_coe_apply]
  simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]

private theorem angleCos_half (θ : UnitAddCircle) :
    angleCos (θ + ((1/2:ℝ):UnitAddCircle)) = -angleCos θ := by
  induction θ using QuotientAddGroup.induction_on with
  | _ x =>
    change angleCos ((x+(1/2):ℝ):UnitAddCircle) = -angleCos (x:UnitAddCircle)
    rw [angleCos_coe,angleCos_coe,show 2*π*(x+1/2)=2*π*x+π by ring,cos_add_pi]

private theorem angleKernel_integral {a : ℝ} (ha : 0 < a) :
    (∫ θ, angleKernel a θ ∂AddCircle.haarAddCircle) ≤ √(π/(8*a)) := by
  have hμ : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
  rw [← hμ, ← UnitAddCircle.integral_preimage (-(1/2):ℝ)]
  have hgauss := integrable_exp_neg_mul_sq (by positivity : 0 < 8*a)
  calc
    _ ≤ ∫ x in Ioc (-(1/2):ℝ) (-(1/2)+1), exp (-(8*a)*x^2) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hgauss.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [angleKernel,angleCos_coe]
      apply exp_le_exp.mpr
      have hx' : |2*π*x| ≤ π := by
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hx.1.le),
          mul_nonneg pi_pos.le (sub_nonneg.mpr hx.2)]
      have hcos := cos_le_one_sub_mul_cos_sq hx'
      have hsquare : 2/π^2*(2*π*x)^2 = 8*x^2 := by field_simp; ring
      rw [hsquare] at hcos
      nlinarith [mul_le_mul_of_nonneg_left hcos ha.le]
    _ ≤ ∫ x : ℝ, exp (-(8*a)*x^2) := setIntegral_le_integral hgauss (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    _ = _ := integral_gaussian _

private theorem angleKernel_reflect (a : ℝ) :
    (∫ θ : UnitAddCircle, exp (-a*(1+angleCos θ)) ∂AddCircle.haarAddCircle) =
      ∫ θ, angleKernel a θ ∂AddCircle.haarAddCircle := by
  have h := integral_add_right_eq_self (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (angleKernel a) ((1/2:ℝ):UnitAddCircle)
  simpa only [angleKernel,angleCos_half,sub_neg_eq_add] using h

private theorem moment_domination (n : ℕ) (θ : UnitAddTorus (Fin 5)) :
    (walkCosineAverage 5 θ)^(2*n) ≤
      (∏ i, angleKernel (2*n/5) (θ i)) +
      ∏ i, exp (-(2*(n:ℝ)/5)*(1+angleCos (θ i))) := by
  let x := walkCosineAverage 5 θ
  let a := 2*(n:ℝ)/5
  have hsum : ∑ i, angleCos (θ i) = 5*x := by
    dsimp [x,walkCosineAverage,angleCos]; norm_num; ring
  have hplus : ∏ i, angleKernel a (θ i) = exp ((2*(n:ℝ))*(x-1)) := by
    simp only [angleKernel, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one,hsum]
    congr 1; dsimp [a]; ring
  have hminus : ∏ i, exp (-a*(1+angleCos (θ i))) = exp ((2*(n:ℝ))*(-x-1)) := by
    simp only [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hsum]
    congr 1; dsimp [a]; ring
  change x^(2*n) ≤ (∏ i, angleKernel a (θ i)) + ∏ i, exp (-a*(1+angleCos (θ i)))
  rw [hplus,hminus]
  have h (y : ℝ) (hy : 0 ≤ y) : y^(2*n) ≤ exp ((2*(n:ℝ))*(y-1)) := by
    have hy' : y ≤ exp (y-1) := by linarith [Real.add_one_le_exp (y-1)]
    have hpow := pow_le_pow_left₀ hy hy' (2*n)
    simpa [← Real.exp_nat_mul] using hpow
  by_cases hx : 0 ≤ x
  · exact (h x hx).trans (le_add_of_nonneg_right (exp_pos _).le)
  · have hu := h (-x) (by linarith)
    rw [(even_two.mul_right n).neg_pow] at hu
    exact hu.trans (le_add_of_nonneg_left (exp_pos _).le)

theorem freeProbability_five_decay (n : ℕ) (hn : 0 < n) :
    freeProbability (2*n) (0:Grid 5) 0 ≤ 2*(n:ℝ)^(-(5/2):ℝ) := by
  let a := 2*(n:ℝ)/5
  have ha : 0 < a := by dsimp [a]; positivity
  let gp (θ : UnitAddTorus (Fin 5)) := ∏ i, angleKernel a (θ i)
  let gm (θ : UnitAddTorus (Fin 5)) := ∏ i, exp (-a*(1+angleCos (θ i)))
  have hcos : Continuous angleCos := Complex.continuous_re.comp (fourier 1).continuous
  have hgp : Continuous gp := by dsimp [gp,angleKernel]; fun_prop
  have hgm : Continuous gm := by dsimp [gm]; fun_prop
  have igp := hgp.integrable_of_hasCompactSupport (μ := walkAngleLaw 5) (HasCompactSupport.of_compactSpace _)
  have igm := hgm.integrable_of_hasCompactSupport (μ := walkAngleLaw 5) (HasCompactSupport.of_compactSpace _)
  have hpint : (∫ θ, gp θ ∂walkAngleLaw 5) = (∫ θ, angleKernel a θ ∂AddCircle.haarAddCircle)^5 := by
    simpa only [gp,walkAngleLaw,Fintype.card_fin] using integral_fintype_prod_eq_pow (ι := Fin 5)
      (μ := AddCircle.haarAddCircle) (angleKernel a)
  have hmint : (∫ θ, gm θ ∂walkAngleLaw 5) = (∫ θ, angleKernel a θ ∂AddCircle.haarAddCircle)^5 := by
    simpa only [gm,walkAngleLaw,Fintype.card_fin,angleKernel_reflect] using integral_fintype_prod_eq_pow (ι := Fin 5)
      (μ := AddCircle.haarAddCircle) (fun θ => exp (-a*(1+angleCos θ)))
  rw [freeProbability_return_moment]
  calc
    _ ≤ ∫ θ, gp θ+gm θ ∂walkAngleLaw 5 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (even_two.mul_right n).pow_nonneg _)
        (igp.add igm) (Filter.Eventually.of_forall (moment_domination n))
    _ = 2*(∫ θ, angleKernel a θ ∂AddCircle.haarAddCircle)^5 := by
      rw [integral_add igp igm,hpint,hmint]; ring
    _ ≤ 2*(√(π/(8*a)))^5 := by
      gcongr
      · exact integral_nonneg fun _ => (exp_pos _).le
      · exact angleKernel_integral ha
    _ ≤ _ := by
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      have hπ : π/(8*a) ≤ (n:ℝ)⁻¹ := by
        rw [← one_div, div_le_div_iff₀ (by positivity) hn']
        dsimp [a]
        nlinarith [mul_le_mul_of_nonneg_right pi_lt_d2.le hn'.le]
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hπ) 5
      have hpow : (√((n:ℝ)⁻¹))^5 = (n:ℝ)^(-(5/2):ℝ) := by
        rw [Real.sqrt_inv, Real.sqrt_eq_rpow, inv_pow, Real.rpow_neg hn'.le]
        congr 1
        rw [show (5/2:ℝ) = (1/2)*(5:ℕ) by norm_num, Real.rpow_mul hn'.le, Real.rpow_natCast]
      rw [hpow] at h
      linarith

/-- Direct application of the certified numerical tails to the physical
walk, with both bounds uniform from dimension five on. -/
theorem actual_return_series_bounds {d : ℕ} (hd : 5 ≤ d) :
    Summable (fun n => freeProbability (2*n) (0:Grid d) 0) ∧
    Summable (fun n : ℕ => (2*(n:ℝ)+1)*freeProbability (2*n) (0:Grid d) 0) ∧
    (∑' n, freeProbability (2*n) (0:Grid d) 0) < 1.26 ∧
    (∑' n : ℕ, (2*(n:ℝ)+1)*freeProbability (2*n) (0:Grid d) 0) < 5.2 := by
  let p (n : ℕ) := freeProbability (2*n) (0:Grid d) 0
  have hdim := freeProbability_even_dimension_le (by decide : 0 < 5) hd
  obtain ⟨h₂,h₄,h₆⟩ := freeProbability_short_5D
  apply ReturnSeries.return_series_bounds p (fun n => freeProbability_nonneg ..)
  · exact freeProbability_le_one (by omega) _ _ _
  · exact (hdim 1).trans_eq h₂
  · exact (hdim 2).trans_eq h₄
  · intro n hn _
    exact ((hdim n).trans (freeProbability_even_antitone (by decide : 0 < 5) hn)).trans_eq h₆
  · intro n hn
    exact (hdim n).trans (freeProbability_five_decay n (by omega))

end
end RFHeisenberg.KilledWalk
