import RFHeisenberg.RawTorqueAtAllAngles

/-! Uniform moments of the actual angle-dependent residual before the local
cutoff, with and without the mass term. The majorant is measurable and works
on all angles of the same unit-square disorder sample. -/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

def rawTorqueAmplitude (A μ : ℝ) (x : Site d N) (g : Field d N) :=
  (15*(d:ℝ)+25) * torqueNeighborhood A μ x g ^ 5

theorem rawTorqueAmplitude_continuous (hd : 5≤d) (A μ : ℝ) (x : Site d N) :
    Continuous (rawTorqueAmplitude A μ x) :=
  continuous_const.mul ((torqueNeighborhood_continuous hd A μ x).pow 5)

theorem rawTorqueAmplitude_moment (d : ℕ) (hd : 5≤d) {A : ℝ} (hA : 0≤A) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ x : Site d N,
      (∫ g, (rawTorqueAmplitude A μ x g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  obtain ⟨C,hC,H⟩ := torqueNeighborhood_moment d hd hA (5*v+4)
  refine ⟨(15*(d:ℝ)+25)^(2*v+2)*C,by positivity,?_⟩
  intro N μ hm hμ hN x
  simp only [rawTorqueAmplitude,mul_pow,←pow_mul,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [show 5*(2*v+2)=2*(5*v+4)+2 by omega] using H hm hμ hN x

def masslessAngularStationarity (g : Field d N) (t s : ℝ) (v : Site d N → ℝ) (x : Site d N) :=
  ∑ e, pinnedIncidence d N e x * sin (pinnedGradient v e) - t*transverse g (s+v x) x

theorem physical_raw_torque_all_angles :
    ∃ A : ℝ, 0≤A ∧ ∀ {d N : ℕ}, 0<d → ∀ {μ t : ℝ}, 0<μ → μ≤1 → 0≤t → t≤1 →
    ∀ (g : Field d N) (x : Site d N), (∀ i, |g x i|≤1) → ∀ s,
      let v := fun y => rawAngleCorrection μ t y g s
      let main := t^4*meanFourthTorque μ s x
      |angularStationarity g μ t s v x-main| ≤ t^5*rawTorqueAmplitude A μ x g ∧
      |masslessAngularStationarity g t s v x-main| ≤ (t^5+t*μ^2)*rawTorqueAmplitude A μ x g := by
  obtain ⟨A,hA,H⟩ := siteJet_bound
  refine ⟨A,hA,?_⟩
  intro d N hd μ t hm hμ ht ht₁ g x hg s v main
  let h := pinnedAngularJet g μ s
  let q := centeredAngularFourth g μ s
  let B := torqueNeighborhood A μ x g
  let a := fun y => rawAngleBudget A μ y g
  obtain ⟨hB,hs,he⟩ := torqueNeighborhood_bounds hA μ x g
  have hsite := (H g μ s x).trans hs
  have hedge (e : PinnedEdgeSlot d N) (hh : pinnedIncidence d N e x≠0) :
      localJetSize (pinnedGradient h.first e) (pinnedGradient h.second e) (pinnedGradient h.third e)
        (pinnedGradient q e) ≤ B :=
    (bondJet_bound h.first h.second h.third q a (H g μ s) e).trans (he e hh)
  have htr := quarticTrigBudget_cap hm.le hμ ht ht₁ g s x h q hg hB hsite hedge
  have hp := (torqueTailPolynomial_budget hd g μ s x).trans
    (torqueCoefficientBudget_cap hm.le hμ g s x hg hB hsite hedge)
  have hpoly := mul_le_mul_of_nonneg_left hp (pow_nonneg ht 5)
  have hraw := physical_centered_torque_error hd g hm s t (by simpa only [abs_of_nonneg ht] using ht₁) x
  dsimp only at hraw
  rw [abs_of_nonneg ht] at hraw
  have mainb : |angularStationarity g μ t s v x-main|≤t^5*rawTorqueAmplitude A μ x g := by
    change |angularStationarity g μ t s (quarticAngleAt t h q) x-t^4*meanFourthTorque μ s x| ≤
      t^5*((15*(d:ℝ)+25)*B^5)
    exact hraw.trans ((add_le_add htr hpoly).trans (by dsimp only [B];ring_nf;exact le_rfl))
  refine ⟨mainb,?_⟩
  have hdif : masslessAngularStationarity g t s v x-main =
      (angularStationarity g μ t s v x-main)-μ^2*sin (v x) := by
    unfold masslessAngularStationarity angularStationarity;ring
  rw [hdif]
  have hangle : |v x|≤t*B := (scaledQuartic_bound ht ht₁ ..).trans (mul_le_mul_of_nonneg_left hsite ht)
  have hsin := (abs_sin_le_abs (x:=v x)).trans hangle
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hBd : B≤rawTorqueAmplitude A μ x g := by
    change B≤(15*(d:ℝ)+25)*B^5
    have h5 : B≤B^5 := by simpa only [pow_one] using pow_le_pow_right₀ hB (show 1≤5 by decide)
    have hdim : (0:ℝ)≤d := Nat.cast_nonneg d
    exact h5.trans (le_mul_of_one_le_left (pow_nonneg hB₀ _) (by linarith only [hdim]))
  have hM := mul_le_mul_of_nonneg_left (hsin.trans (mul_le_mul_of_nonneg_left hBd ht)) (sq_nonneg μ)
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg μ)]
  linarith only [mainb,hM]

theorem physical_mean_fourth_uniform (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (x : Site d N) (s : ℝ),
      |meanFourthTorque μ s x| ≤ C := by
  obtain ⟨A,hA,H⟩ := siteJet_bound
  obtain ⟨C,hC,HC⟩ := torqueNeighborhood_moment d hd hA 2
  let K := 6*(d:ℝ)+10
  have hK : 0≤K := by dsimp [K];positivity
  refine ⟨K*C,mul_nonneg hK hC,?_⟩
  intro N μ hm hμ hN x s
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  have hbound : ∀ᵐ g ∂ν, |meanFourthTorque μ s x|≤K*(torqueNeighborhood A μ x g)^6 := by
    filter_upwards [ae_field_in_square (Site d N) (by norm_num : 0<(1:ℝ))] with g hg
    obtain ⟨hB,hs,he⟩ := torqueNeighborhood_bounds hA μ x g
    have Hs := (H g μ s x).trans hs
    have He := fun e hh => (bondJet_bound _ _ _ _ _ (H g μ s) e).trans (he e hh)
    apply (meanFourthTorque_sample_bound (by omega) g μ s x).trans
    apply (torqueCoefficientBudget_cap hm.le hμ g s x (fun i => abs_le.mpr (hg x i)) hB Hs He).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by decide)) hK
  have hc := (torqueNeighborhood_continuous hd A μ x).pow 6
  have h := integral_mono_ae (integrable_const (|meanFourthTorque μ s x|))
    ((integrable_continuous_square (by norm_num) hc).const_mul K) hbound
  simp [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (HC hm hμ hN x) hK)

end
end RFHeisenberg
