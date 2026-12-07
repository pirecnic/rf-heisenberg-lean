import RFHeisenberg.RawTorqueAtAllAngles

/-! Cubic Taylor payment for the full, uncut quartic endpoint flux. -/
namespace RFHeisenberg
open Real MeasureTheory
noncomputable section
variable {d N : ℕ}

private theorem quartic_tails {t : ℝ} (ht : 0≤t) (ht₁ : t≤1) (a b c f : ℝ) :
    let z := quarticAngleValue t a b c f
    let K := localJetSize a b c f
    |z-t*a|≤t^2*K ∧ |z-t*a-t^2*b|≤t^3*K := by
  intro z K
  have h₂ : t^3≤t^2 := pow_le_pow_of_le_one ht ht₁ (by decide)
  have h₄ : t^4≤t^2 := pow_le_pow_of_le_one ht ht₁ (by decide)
  have h₃ : t^4≤t^3 := pow_le_pow_of_le_one ht ht₁ (by decide)
  have he₁ : z-t*a=t^2*b+t^3*c+t^4*f := by dsimp [z,quarticAngleValue];ring
  have he₂ : z-t*a-t^2*b=t^3*c+t^4*f := by dsimp [z,quarticAngleValue];ring
  rw [he₁]
  have he : t^2*b+t^3*c+t^4*f-t^2*b=t^3*c+t^4*f := by ring
  rw [he]
  dsimp only [K,localJetSize]
  have hsum := (abs_add_le (t^2*b+t^3*c) (t^4*f)).trans
    (add_le_add_right (abs_add_le (t^2*b) (t^3*c)) _)
  have hs₂ := abs_add_le (t^3*c) (t^4*f)
  simp only [abs_mul,abs_of_nonneg (pow_nonneg ht _)] at hsum hs₂
  constructor
  · linarith only [hsum,mul_le_mul_of_nonneg_right h₂ (abs_nonneg c),mul_le_mul_of_nonneg_right h₄ (abs_nonneg f),
      mul_nonneg (sq_nonneg t) (abs_nonneg a)]
  · linarith only [hs₂,mul_le_mul_of_nonneg_right h₃ (abs_nonneg f),mul_nonneg (pow_nonneg ht 3) (abs_nonneg a),
      mul_nonneg (pow_nonneg ht 3) (abs_nonneg b)]

theorem fluxRemainderBudget_quartic {t K : ℝ} (ht : 0≤t) (ht₁ : t≤1) (hK : 1≤K)
    (a b c f u v w q : ℝ) (hg : localJetSize a b c f≤K) (hd : localJetSize u v w q≤K) :
    fluxRemainderBudget t (quarticAngleValue t a b c f) (quarticAngleValue t u v w q) a b u ≤
      7*t^3*K^4 := by
  let z := quarticAngleValue t a b c f
  let D := quarticAngleValue t u v w q
  have hK₀ := zero_le_one.trans hK
  have tz : |z|≤t*K := (scaledQuartic_bound ht ht₁ ..).trans (mul_le_mul_of_nonneg_left hg ht)
  have tD : |D|≤t*K := (scaledQuartic_bound ht ht₁ ..).trans (mul_le_mul_of_nonneg_left hd ht)
  have tK : t*K≤K := mul_le_of_le_one_left hK₀ ht₁
  have hc : |z|^3≤(t*K)^3 := pow_le_pow_left₀ (abs_nonneg _) tz 3
  have hfactor : 1+|D|≤2*K := by linarith only [tD,tK,hK]
  have htrig := mul_le_mul hfactor (mul_le_mul_of_nonneg_left hc (by norm_num : 0≤(2:ℝ)))
    (mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg _) 3)) (by positivity : 0≤2*K)
  have hU : |u|≤K := by unfold localJetSize at hd;linarith only [hd,abs_nonneg v,abs_nonneg w,abs_nonneg q]
  have hTU : |t*u|≤t*K := by rw [abs_mul,abs_of_nonneg ht];exact mul_le_mul_of_nonneg_left hU ht
  obtain ⟨z₁,z₂⟩ := quartic_tails ht ht₁ a b c f
  obtain ⟨D₁,_⟩ := quartic_tails ht ht₁ u v w q
  have h₂ := z₂.trans (mul_le_mul_of_nonneg_left hg (pow_nonneg ht 3))
  have h₃ := mul_le_mul (D₁.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg t))) tz (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul hTU (z₁.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg t))) (abs_nonneg _) (by positivity)
  have hK₂ : K^2≤K^4 := pow_le_pow_right₀ hK (by decide)
  have hK₁ : K≤K^4 := by simpa only [pow_one] using pow_le_pow_right₀ hK (show 1≤4 by decide)
  change (1+|D|)*(2*|z|^3)+|z-t*a-t^2*b|+|D-t*u| * |z|+|t*u| * |z-t*a| ≤ _
  change |z-t*a-t^2*b|≤_ at h₂
  change |D-t*u| * |z|≤_ at h₃
  change |t*u| * |z-t*a|≤_ at h₄
  linarith only [htrig,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hK₂ (pow_nonneg ht 3),
    mul_le_mul_of_nonneg_left hK₁ (pow_nonneg ht 3)]

theorem angle_slope_jet :
    ∃ A : ℝ, 0≤A ∧ ∀ {d N : ℕ} (g : Field d N) (μ s : ℝ) (x : Site d N),
    let h (i : ℕ) := deriv (fun a => physicalResponseOfOrder g μ a i x) s
    localJetSize (h 1) (h 2) (h 3) (h 4)≤rawAngleBudget A μ x g := by
  obtain ⟨A,hA,H⟩ := physical_response_sample_bound (j:=4) (Or.inr rfl) 1
  refine ⟨A,hA,?_⟩
  intro d N g μ s x h
  have h₁ : |h 1|≤firstAngularAmplitude μ x g := by
    simpa [h,physicalResponseOfOrder] using physical_first_deriv_pointwise μ s x g 1
  have h₄ : |h 4|≤A*responseSampleSum 4 μ x g := by simpa [h] using H g μ x s
  exact add_le_add (add_le_add (add_le_add h₁ (quadratic_sample_bounds μ x g s).2)
    (thirdAngleBudget_bounds μ x g s).2) h₄

theorem raw_slope_polynomial (g : Field d N) (μ s t : ℝ) (x : Site d N) :
    let h (i : ℕ) := deriv (fun a => physicalResponseOfOrder g μ a i x) s
    deriv (rawAngleCorrection μ t x g) s=quarticAngleValue t (h 1) (h 2) (h 3) (h 4) := by
  intro h
  let f (i : ℕ) (a : ℝ) := physicalResponseOfOrder g μ a i x
  have H := physical_angular_family_differentiable (fun _ => g) id μ s
    (fun _ _ => differentiableAt_const _) differentiableAt_id
  have h₁ : DifferentiableAt ℝ (f 1) s := H.1 x
  have h₂ : DifferentiableAt ℝ (f 2) s := H.2.1 x
  have h₃ : DifferentiableAt ℝ (f 3) s := H.2.2.1 x
  have hz : f 4 = fun u => ∑ i : Fin 5, f 4 (angularNode i)*angularCardinal 4 i u :=
    funext (physical_response_interpolation (Or.inr rfl) g μ x)
  have h₄ : DifferentiableAt ℝ (f 4) s := by
    rw [hz];exact DifferentiableAt.fun_sum (fun i _ =>
      ((angularCardinal_smooth 4 i (v:=1)).differentiable (by norm_num) s).const_mul _)
  exact ((((h₁.hasDerivAt.const_mul t).add (h₂.hasDerivAt.const_mul (t^2))).add
    (h₃.hasDerivAt.const_mul (t^3))).add (h₄.hasDerivAt.const_mul (t^4))).deriv

end
end RFHeisenberg
