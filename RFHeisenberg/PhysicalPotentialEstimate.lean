import RFHeisenberg.PhysicalSitePotential
import RFHeisenberg.CorrectedSiteTorque
import RFHeisenberg.AngularPotential

/-! Estimates NF.3 and NF.5 for the actual potential made from the physical
field and the endpoint primitives, with a single sample bound at every angle. -/

namespace RFHeisenberg
noncomputable section
open Real MeasureTheory Function Set Metric
variable {d N : ℕ}

theorem acceptedCorrection_periodic (μ t δ : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) :
    Periodic (acceptedLocalCorrection μ t δ r x g) endpointPeriod := by
  classical
  unfold acceptedLocalCorrection
  split_ifs
  · exact fun s => localAngleCorrection_periodic μ t r x g s
  · exact fun _ => rfl

private theorem periodic_coe_toReal (f : ℝ → ℝ) (hf : Periodic f (2*Real.pi)) (s : ℝ) :
    f ((s : Real.Angle).toReal) = f s := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.coe_toReal (s : Real.Angle))
  have hs : (s : Real.Angle).toReal = s+(k:ℝ)*(2*Real.pi) := by linarith
  rw [hs,hf.int_mul k s]

private theorem scale_bounds {μ t : ℝ} (ht : 0≤t) (r N : ℕ) :
    0≤siteTorqueErrorScale N r μ t ∧ t^5≤siteTorqueErrorScale N r μ t := by
  have hh : 0 ≤ (if N≤r then (0:ℝ) else t*exp (-(μ/256*r))) := by split <;> positivity
  unfold siteTorqueErrorScale
  constructor <;> linarith only [hh,mul_nonneg ht (sq_nonneg μ),pow_nonneg ht 5]

private theorem centered_harmonic_estimate {V f : ℝ → ℝ} {a b ε : ℝ}
    (hP : Periodic V endpointPeriod) (hV : ∀ s, HasDerivAt V (f s-b) s)
    (hf : ∀ s, |f s-a*sin (4*s)|≤ε) :
    ∀ s, |deriv V s-a*sin (4*s)|≤2*ε := by
  let D (s : ℝ) := V s-axisPotential a s
  have hD (s) : HasDerivAt D (f s-b-a*sin (4*s)) s :=
    (hV s).sub (axisPotential_deriv a s)
  have he : D 0=D endpointPeriod := by
    have H := hP 0
    rw [zero_add] at H
    have hh : 4*endpointPeriod=4*(2*π) := rfl
    simp only [D,H,axisPotential,mul_zero,cos_zero,hh]
    rw [show (4:ℝ)*(2*π)=2*(2*π)+2*π+2*π by ring]
    simp [two_mul,cos_add, sin_add]
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_zero (show 0<endpointPeriod by unfold endpointPeriod;positivity)
    (continuous_iff_continuousAt.mpr (fun z => (hD z).continuousAt)).continuousOn he (fun z _ => hD z)
  have hb : |b|≤ε := by convert hf z using 1;congr 1;linarith
  intro s
  rw [(hV s).deriv,sub_right_comm]
  exact (abs_sub ..).trans ((add_le_add (hf s) hb).trans_eq (by ring))

/-- Uniform force estimate after multiplying by the actual angular Jacobian
and centering the whole force. The upper bound on the moment is independent
of both the read radius and the physical box. -/
theorem physical_potential_force (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ (g : Field d N), (∀ i, |g x i|≤1) → ∀ s,
        |deriv (sitePotential g t (fun y => acceptedLocalCorrection μ t δ r y g) x) s -
          t^4*massiveFourthCoefficient d N (μ^2) x*sin (4*s)| ≤
        siteTorqueErrorScale N r μ t*Y g) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  obtain ⟨a,ha,H⟩ := corrected_massless_torque d hd hδ v
  obtain ⟨A,hA,hcorr⟩ := localAngleCorrection_majorized
  obtain ⟨c,hc,G⟩ := localAngleBudget_moment d hd hA v
  obtain ⟨K,hK,HK⟩ := physical_mean_fourth_uniform d hd
  let n := 2*v+2
  let k := 2*(1+δ)
  have hk : 0≤k := by dsimp [k];positivity
  let m := 2*K
  have hm₀ : 0≤m := by dsimp [m];positivity
  refine ⟨2^n*(k^n*a+m^n*c),by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ r x
  obtain ⟨W,hW,W₀,HW,IW⟩ := H hm hμ hN ht ht₁ r x
  let B := localAngleBudget A μ r x
  have hB : Continuous B := readBall_mean_continuous x r _ (rawAngleBudget_continuous hd A μ x)
  have B₀ g : 0≤B g := integral_nonneg (fun _ => rawAngleBudget_nonneg hA ..)
  let Y g := k*W g+m*B g
  refine ⟨Y,(continuous_const.mul hW).add (continuous_const.mul hB),
    fun g => add_nonneg (mul_nonneg hk (W₀ g)) (mul_nonneg hm₀ (B₀ g)),?_,?_⟩
  · intro g hg
    let u y := acceptedLocalCorrection μ t δ r y g
    let V := sitePotential g t u x
    let f := siteForce g t u x
    let b := massiveFourthCoefficient d N (μ^2) x
    let R := siteTorqueErrorScale N r μ t
    obtain ⟨hR,ht5⟩ := scale_bounds (μ:=μ) ht r N
    obtain ⟨hper,hder⟩ := physical_sitePotential_derivative g t u
      (fun y => acceptedLocalCorrection_C1 (by omega) ..)
      (fun y s => acceptedCorrection_periodic μ t δ r y g s) x
    have hmean s : meanFourthTorque μ s x=b*sin (4*s) := mean_fourth_torque (by omega) μ s x
    have hF (s) : |f s-t^4*b*sin (4*s)|≤R*((1+δ)*W g+K*B g) := by
      let S := masslessAngularStationarity g t s (fun y => u y s) x
      let D := deriv (u x) s
      let Q := meanFourthTorque μ s x
      have hD : |D|≤δ ∧ |D|≤t*B g := by
        classical
        dsimp only [D,u]
        unfold acceptedLocalCorrection
        split_ifs with h
        · obtain ⟨p,q,hp,hq,hpq⟩ := h
          exact ⟨by linarith only [hp s,hq s,hpq,abs_nonneg (localAngleCorrection μ t r x g s)],
            (hcorr hd μ ht ht₁ r x g s).2⟩
        · simpa only [deriv_const,abs_zero] using And.intro hδ.le (mul_nonneg ht (B₀ g))
      have hfactor : |1+D|≤1+δ := by
        calc
          |1+D|≤|1|+|D| := abs_add_le 1 D
          _≤1+δ := by simpa using add_le_add_left hD.1 (1:ℝ)
      have hmain := mul_le_mul hfactor (HW g hg s) (abs_nonneg _) (by linarith only [hδ] : 0≤1+δ)
      have hprod := mul_le_mul hD.2 (HK hm hμ hN x s) (abs_nonneg _) (mul_nonneg ht (B₀ g))
      have hp := mul_le_mul_of_nonneg_left hprod (pow_nonneg ht 4)
      have he : f s-t^4*b*sin (4*s)=(1+D)*(S-t^4*Q)+t^4*(D*Q) := by
        change (1+D)*S-t^4*b*sin (4*s)=_
        dsimp only [Q];rw [hmean];ring
      have hmain' : |1 + D| * |S - t^4 * Q| ≤ (1 + δ) * (R * W g) := by
        simpa only [S, Q] using hmain
      have hconst : 0≤K*B g := mul_nonneg hK (B₀ g)
      have htail : t ^ 4 * (|D| * |Q|) ≤ R * (K * B g) := by
        have hpow : t^5≤R := ht5
        have hQ : |Q|≤K := by simpa only [Q] using HK hm hμ hN x s
        calc
          t ^ 4 * (|D| * |Q|) ≤ t ^ 4 * (t * B g * K) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht 4)
            calc
              |D| * |Q| ≤ (t * B g) * |Q| := mul_le_mul_of_nonneg_right hD.2 (abs_nonneg Q)
              _ ≤ (t * B g) * K := mul_le_mul_of_nonneg_left hQ
                (mul_nonneg ht (B₀ g))
          _ = t ^ 5 * (K * B g) := by ring
          _ ≤ R * (K * B g) := mul_le_mul_of_nonneg_right ht5 hconst
      have hsum : |1 + D| * |S - t^4 * Q| + t^4 * (|D| * |Q|) ≤
          (1 + δ) * (R * W g) + R * (K * B g) := add_le_add hmain' htail
      rw [he]
      calc
        |((1 + D) * (S - t ^ 4 * Q) + t ^ 4 * (D * Q))| ≤
            |1 + D| * |S - t ^ 4 * Q| + t ^ 4 * (|D| * |Q|) := by
          calc
            _ ≤ |(1 + D) * (S - t ^ 4 * Q)| + |t ^ 4 * (D * Q)| := abs_add_le _ _
            _ = _ := by simp [abs_mul, abs_of_nonneg (pow_nonneg ht 4)]
        _ ≤ R * ((1 + δ) * W g + K * B g) := by
          calc
            _ ≤ (1 + δ) * (R * W g) + R * (K * B g) := hsum
            _ = R * ((1 + δ) * W g + K * B g) := by ring
    intro s
    have hh := centered_harmonic_estimate hper hder hF s
    exact hh.trans_eq (by dsimp only [Y,k,m,R];ring)
  · apply budget_sum_moment v (mul_nonneg (pow_nonneg hk _) ha) (mul_nonneg (pow_nonneg hm₀ _) hc)
      (fun g => mul_nonneg hk (W₀ g)) (fun g => mul_nonneg hm₀ (B₀ g))
      (integrable_continuous_square (by norm_num) ((continuous_const.mul hW).pow n))
      (integrable_continuous_square (by norm_num) ((continuous_const.mul hB).pow n))
    · simp only [mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left IW (pow_nonneg hk _)
    · simp only [mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (G hm hμ hN r x) (pow_nonneg hm₀ _)

/-- A physical, samplewise four-well lower bound for the local angular
potential. The only random remainder is the same volume-uniform majorant
already used in the force estimate. -/
theorem physical_potential_well_lower (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ,
      Continuous Y ∧ (∀ g, 0≤Y g) ∧
      (∫ g, Y g^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C ∧
      ∀ (g : Field d N), (∀ i, |g x i|≤1) → ∀ q : Real.Angle,
        (t^4*massiveFourthCoefficient d N (μ^2) x/4)*(32/Real.pi^2)*
            (infDist q fourWells)^2 -
          siteTorqueErrorScale N r μ t*Y g*dist q 0 ≤
        sitePotential g t (fun y => acceptedLocalCorrection μ t δ r y g) x q.toReal -
          sitePotential g t (fun y => acceptedLocalCorrection μ t δ r y g) x 0 := by
  obtain ⟨C,hC,H⟩ := physical_potential_force d hd hδ v
  refine ⟨C,hC,?_⟩
  intro N μ t hm hμ hN ht ht₁ r x
  obtain ⟨Y,hY,hY₀,hF,hI⟩ := H hm hμ hN ht ht₁ r x
  refine ⟨Y,hY,hY₀,hI,?_⟩
  intro g hg q
  let u (y : Site d N) := acceptedLocalCorrection μ t δ r y g
  let V (q : Real.Angle) := sitePotential g t u x q.toReal
  have hdata := physical_sitePotential_derivative g t u
    (fun y => acceptedLocalCorrection_C1 (by omega) μ t δ r y g)
    (fun y s => acceptedCorrection_periodic μ t δ r y g s) x
  have hperiod : Periodic (sitePotential g t u x) (2*Real.pi) := by
    simpa [endpointPeriod] using hdata.1
  have hderiv := hdata.2
  have hVlift : (fun z : ℝ => V (z : Real.Angle)) = sitePotential g t u x := by
    funext s
    exact periodic_coe_toReal _ hperiod s
  have hv (s : ℝ) : DifferentiableAt ℝ (fun z : ℝ => V (z : Real.Angle)) s := by
    rw [hVlift]
    exact (hderiv s).differentiableAt
  let a := t^4*massiveFourthCoefficient d N (μ^2) x
  have ha : 0≤a := by
    dsimp [a]
    have hb := KilledWalk.physical_coefficient_QS2 hd (sq_nonneg μ) x
    have hb' : 0 < massiveFourthCoefficient d N (μ^2) x :=
      lt_of_lt_of_le (by positivity) hb
    exact mul_nonneg (pow_nonneg ht 4) hb'.le
  have he (s : ℝ) :
      |deriv (fun z : ℝ => V (z : Real.Angle)) s-a*sin (4*s)|≤
        siteTorqueErrorScale N r μ t*Y g := by
    rw [hVlift]
    simpa only [a, u] using hF g hg s
  simpa [V, Real.Angle.coe_toReal, a, u] using
    point_potential_lower V ha hv he q

end
end RFHeisenberg
