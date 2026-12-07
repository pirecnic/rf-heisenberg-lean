import RFHeisenberg.AngularQuarterTurn
import RFHeisenberg.ResponseAngularMoments
import RFHeisenberg.LowFactorMoments
import RFHeisenberg.SquareReadContraction

/-! # One positive majorant for the quartic change and its angular derivative -/
namespace RFHeisenberg
open Real MeasureTheory
noncomputable section
variable {d N : ℕ}

def secondSampleAngles : Fin 3 → ℝ := ![0,π/2,π/4]

def secondSampleBudget (μ : ℝ) (x : Site d N) (g : Field d N) :=
  16*∑ i : Fin 3, |(pinnedAngularJet g μ (secondSampleAngles i)).second x|

theorem quadratic_sample_bounds (μ : ℝ) (x : Site d N) (g : Field d N) :
    let f := fun s => (pinnedAngularJet g μ s).second x
    ∀ s, |f s|≤secondSampleBudget μ x g ∧ |deriv f s|≤secondSampleBudget μ x g := by
  intro f s
  let a := ∑ i : Fin 3, |f (secondSampleAngles i)|
  have ha : 0≤a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hv (z) : |f z|≤2*a := by
    simpa [f,a,secondSampleAngles,Fin.sum_univ_three,add_assoc] using physical_second_pointwise g μ x z
  have hs : (⨆ s : ℝ, |f s|)≤2*a := ciSup_le hv
  obtain h := second_derivative_bound g μ x 1 s
  change |iteratedDeriv 1 f s| ≤ _ at h
  simp only [iteratedDeriv_one,pow_one] at h
  change |f s|≤16*a ∧ |deriv f s|≤16*a
  constructor
  · linarith only [ha,hv s]
  · linarith only [h,hs]

private theorem second_samples_moment (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} (μ : ℝ) (x : Site d N),
      (∫ g, (secondSampleBudget μ x g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨b,hb,H⟩ := (local_second_value_moments hd).2 v
  let n := 2*v+2
  let B := max 1 b
  have hB : 1≤B := le_max_left _ _
  have hBp : 0≤B := zero_le_one.trans hB
  have hn : 0<n := by dsimp [n];omega
  have hBn : b≤B^n := (le_max_right ..).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hn)
  refine ⟨16^n*(3*B)^n,by positivity,?_⟩
  intro N μ x
  let f (i : Fin 3) (g : Field d N) := |(pinnedAngularJet g μ (secondSampleAngles i)).second x|
  have hc (i : Fin 3) : Continuous (f i) :=
    ((local_second_value_moments hd).1 μ (secondSampleAngles i) x).abs
  have h := moment_sum_le (squareFieldLaw (Site d N) 1) n hn f (fun _ => B) (fun _ => hBp)
    (fun i g => abs_nonneg _) (fun i => integrable_continuous_square (by norm_num) ((hc i).pow n))
    (fun i => (H μ (secondSampleAngles i) x).trans hBn)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  simp only [secondSampleBudget,mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_pow] using h) (by positivity)

def rawAngleBudget (A μ : ℝ) (x : Site d N) (g : Field d N) :=
  firstAngularAmplitude μ x g + secondSampleBudget μ x g + thirdAngleBudget μ x g + A*responseSampleSum 4 μ x g

theorem rawAngleBudget_nonneg {A : ℝ} (hA : 0≤A) (μ : ℝ) (x : Site d N) (g : Field d N) :
    0≤rawAngleBudget A μ x g := by
  have h₃ := (abs_nonneg _).trans ((thirdAngleBudget_bounds μ x g 0).1)
  unfold rawAngleBudget secondSampleBudget firstAngularAmplitude responseSampleSum
  positivity

theorem rawAngleBudget_continuous (hd : 5≤d) (A μ : ℝ) (x : Site d N) :
    Continuous (rawAngleBudget A μ x) := by
  have h₁ : Continuous (firstAngularAmplitude μ x) := by
    unfold firstAngularAmplitude physicalResponseCoordinate;fun_prop
  have h₂ : Continuous (secondSampleBudget μ x) := continuous_const.mul
    (continuous_finset_sum _ (fun i _ => ((local_second_value_moments hd).1 μ (secondSampleAngles i) x).abs))
  exact ((h₁.add h₂).add (thirdAngleBudget_continuous μ x)).add
    (continuous_const.mul (responseSampleSum_continuous (Or.inr rfl) μ x))

theorem rawAngleBudget_moment (d : ℕ) (hd : 5≤d) {A : ℝ} (hA : 0≤A) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ x : Site d N,
      (∫ g, (rawAngleBudget A μ x g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  let n := 2*v+2
  have hn : 0<n := by dsimp [n];omega
  obtain ⟨b₂,h₂,H₂⟩ := second_samples_moment d hd v
  obtain ⟨b₃,h₃,H₃⟩ := thirdAngleBudget_moment d hd v
  obtain ⟨b₄,h₄,H₄⟩ := responseSampleSum_moment d hd 4 v (Or.inr rfl)
  let b₁ : ℝ := n.factorial * (4*exp 10.4)
  have h₁ : 0≤b₁ := by dsimp [b₁];positivity
  let B := max 1 (b₁+b₂+b₃+A^n*b₄)
  have hB : 1≤B := le_max_left _ _
  have hb : b₁+b₂+b₃+A^n*b₄≤B^n := (le_max_right ..).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hB hn)
  have hpos : 0≤A^n*b₄ := by positivity
  refine ⟨(4*B)^n,pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hB)) _,?_⟩
  intro N μ hm h₀ hN x
  let f : Fin 4 → Field d N → ℝ := ![firstAngularAmplitude μ x,secondSampleBudget μ x,
    thirdAngleBudget μ x,fun g => A*responseSampleSum 4 μ x g]
  have hc₁ : Continuous (firstAngularAmplitude μ x) := by
    unfold firstAngularAmplitude physicalResponseCoordinate;fun_prop
  have hc₂ : Continuous (secondSampleBudget μ x) := continuous_const.mul
    (continuous_finset_sum _ (fun i _ => ((local_second_value_moments hd).1 μ (secondSampleAngles i) x).abs))
  have hc (i : Fin 4) : Continuous (f i) := by
    fin_cases i
    · exact hc₁
    · exact hc₂
    · exact thirdAngleBudget_continuous μ x
    · exact continuous_const.mul (responseSampleSum_continuous (Or.inr rfl) μ x)
  have hn₀ (i : Fin 4) (g : Field d N) : 0≤f i g := by
    fin_cases i
    · exact sqrt_nonneg _
    · change 0≤16*∑ i : Fin 3, _;exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    · exact (abs_nonneg _).trans (thirdAngleBudget_bounds μ x g 0).1
    · exact mul_nonneg hA (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have H (i : Fin 4) : (∫ g, (f i g)^n ∂squareFieldLaw (Site d N) 1)≤B^n := by
    fin_cases i
    · exact (physical_first_amplitude_moment hd μ x n).trans (show b₁≤B^n by linarith only [h₂,h₃,hpos,hb])
    · exact (H₂ μ x).trans (by linarith only [h₁,h₃,hpos,hb])
    · exact (H₃ hm h₀ hN x).trans (by linarith only [h₁,h₂,hpos,hb])
    · change (∫ g, (A*responseSampleSum 4 μ x g)^n ∂_)≤B^n
      simp only [mul_pow,integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (H₄ hm h₀ hN x) (pow_nonneg hA _)).trans
        (by linarith only [h₁,h₂,h₃,hb])
  have Hs := moment_sum_le (squareFieldLaw (Site d N) 1) n hn f (fun _ => B) (fun _ => zero_le_one.trans hB)
    hn₀ (fun i => integrable_continuous_square (by norm_num) ((hc i).pow n)) H
  have he (g : Field d N) : (∑ i, f i g) = rawAngleBudget A μ x g := by
    simp [Fin.sum_univ_four,f,rawAngleBudget,add_assoc]
  simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using Hs

private theorem bound_quartic_combination {t u v w z a b c e : ℝ} (ht : 0≤t) (ht₁ : t≤1)
    (hu : |u|≤a) (hv : |v|≤b) (hw : |w|≤c) (hz : |z|≤e) :
    |t*u+t^2*v+t^3*w+t^4*z| ≤ t*(a+b+c+e) := by
  have powBound (k : ℕ) (hk : 1≤k) : t^k≤t := by simpa only [pow_one] using pow_le_pow_of_le_one ht ht₁ hk
  have term (q Q : ℝ) (k : ℕ) (hk : 1≤k) (hq : |q|≤Q) : |t^k*q|≤t*Q := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_mul (powBound k hk) hq (abs_nonneg _) ht
  have h₁ : |t*u| ≤ t*a := by simpa using term u a 1 (by decide) hu
  have h₂ := term v b 2 (by decide) hv
  have h₃ := term w c 3 (by decide) hw
  have h₄ := term z e 4 (by decide) hz
  linarith only [h₁,h₂,h₃,h₄,abs_add_le (t*u) (t^2*v),abs_add_le (t*u+t^2*v) (t^3*w),
    abs_add_le (t*u+t^2*v+t^3*w) (t^4*z)]

theorem rawAngleCorrection_majorized :
    ∃ A : ℝ, 0≤A ∧ ∀ {d N : ℕ} (μ : ℝ) {t : ℝ}, 0≤t → t≤1 →
    ∀ (x : Site d N) (g : Field d N) (s : ℝ),
      |rawAngleCorrection μ t x g s| ≤ t*rawAngleBudget A μ x g ∧
      |deriv (rawAngleCorrection μ t x g) s| ≤ t*rawAngleBudget A μ x g := by
  obtain ⟨a,ha,H₀⟩ := physical_response_sample_bound (j:=4) (Or.inr rfl) 0
  obtain ⟨b,hb,H₁⟩ := physical_response_sample_bound (j:=4) (Or.inr rfl) 1
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  intro d N μ t ht ht₁ x g s
  let j (s : ℝ) := pinnedAngularJet g μ s
  let u (s : ℝ) := (j s).first x
  let v (s : ℝ) := (j s).second x
  let w (s : ℝ) := (j s).third x
  let z (s : ℝ) := centeredAngularFourth g μ s x
  have hh₀ : |u s|≤firstAngularAmplitude μ x g := by
    simpa [u,j] using physical_first_deriv_pointwise μ s x g 0
  have hh₁ : |deriv u s|≤firstAngularAmplitude μ x g := by
    simpa [u,j] using physical_first_deriv_pointwise μ s x g 1
  have hv := quadratic_sample_bounds μ x g s
  have hw := thirdAngleBudget_bounds μ x g s
  have hZ : 0≤responseSampleSum 4 μ x g := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hz₀ : |z s|≤(a+b)*responseSampleSum 4 μ x g := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hZ)
    simpa [z,physicalResponseOfOrder] using H₀ g μ x s
  have hz₁ : |deriv z s|≤(a+b)*responseSampleSum 4 μ x g := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hZ)
    simpa [z,physicalResponseOfOrder] using H₁ g μ x s
  refine ⟨bound_quartic_combination ht ht₁ hh₀ hv.1 hw.1 hz₀,?_⟩
  have H := physical_angular_family_differentiable (fun _ => g) id μ s
    (fun _ _ => differentiableAt_const _) differentiableAt_id
  have hu : DifferentiableAt ℝ u s := H.1 x
  have hv' : DifferentiableAt ℝ v s := H.2.1 x
  have hw' : DifferentiableAt ℝ w s := H.2.2.1 x
  have hzfun : z = fun u => ∑ i : Fin 5, physicalResponseOfOrder g μ (angularNode i) 4 x*angularCardinal 4 i u :=
    funext (physical_response_interpolation (Or.inr rfl) g μ x)
  have hz' : DifferentiableAt ℝ z s := by
    rw [hzfun];exact DifferentiableAt.fun_sum (fun i _ =>
      ((angularCardinal_smooth 4 i (v:=1)).differentiable (by norm_num) s).const_mul _)
  have hsum := ((((hu.hasDerivAt.const_mul t).add (hv'.hasDerivAt.const_mul (t^2))).add
    (hw'.hasDerivAt.const_mul (t^3))).add (hz'.hasDerivAt.const_mul (t^4))).deriv
  change deriv (fun a => t*u a+t^2*v a+t^3*w a+t^4*z a) s = _ at hsum
  change |deriv (fun a => t*u a+t^2*v a+t^3*w a+t^4*z a) s|≤_
  rw [hsum]
  exact bound_quartic_combination ht ht₁ hh₁ hv.2 hw.2 hz₁

end
end RFHeisenberg
