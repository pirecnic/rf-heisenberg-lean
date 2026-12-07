import RFHeisenberg.PhysicalThirdMoments
import RFHeisenberg.CubicAngularSampling

/-! One measurable sitewise majorant for the cubic response and its angular
derivative, simultaneously at all angles, including a random minimizing angle. -/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

def thirdAngleBudget (μ : ℝ) (x : Site d N) (g : Field d N) :=
  108*cubicSampleSum (fun s => (pinnedAngularJet g μ s).third x)

theorem thirdAngleBudget_bounds (μ : ℝ) (x : Site d N) (g : Field d N) (s : ℝ) :
    |(pinnedAngularJet g μ s).third x| ≤ thirdAngleBudget μ x g ∧
    |deriv (fun r => (pinnedAngularJet g μ r).third x) s| ≤ thirdAngleBudget μ x g := by
  obtain ⟨ha,hb⟩ := physical_third_angle_samples g μ x s
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))),hb⟩

theorem third_value_continuous (μ s : ℝ) (x : Site d N) :
    Continuous (fun g : Field d N => (pinnedAngularJet g μ s).third x) := by
  obtain ⟨P,_,hp⟩ := exists_homogeneous_angular_third μ s x
  simp only [←hp,evalField,MvPolynomial.eval_eq']
  fun_prop

theorem thirdAngleBudget_continuous (μ : ℝ) (x : Site d N) : Continuous (thirdAngleBudget μ x) :=
  continuous_const.mul (continuous_finset_sum _ (fun i _ => (third_value_continuous μ (cubicSamples i) x).abs))

theorem thirdAngleBudget_moment (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ x : Site d N,
      (∫ g, (thirdAngleBudget μ x g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  classical
  let n := 2*v+2
  obtain ⟨A,hA,H⟩ := physical_third_even_moments d hd v
  refine ⟨432^n*(4*A),by positivity,?_⟩
  intro N μ hm h₁ hn x
  let ν := squareFieldLaw (Site d N) 1
  let F (i : Fin 4) (g : Field d N) := |(pinnedAngularJet g μ (cubicSamples i)).third x|
  have hnon (i g) : 0≤F i g := abs_nonneg _
  have hi (i) : Integrable (fun g => (F i g)^n) ν :=
    integrable_continuous_square (by norm_num) ((third_value_continuous μ (cubicSamples i) x).abs.pow n)
  have hF (i) : (∫ g, (F i g)^n ∂ν) ≤ A := by
    have he (y : ℝ) : |y|^n = y^n := by
      rw [show n=2*(v+1) by dsimp [n];omega,pow_mul,pow_mul,sq_abs]
    simpa only [F,he] using H hm h₁ hn (cubicSamples i) x
  have hp (g) : thirdAngleBudget μ x g ^ n ≤ 432^n * ∑ i, F i g ^ n := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => F i g) Finset.univ_nonempty
    have hb := Finset.sum_le_sum (s:=Finset.univ) (fun j hj => hi j hj)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hb
    have ht : thirdAngleBudget μ x g ≤ 432*F i g := by
      change 108*(∑ j, F j g) ≤ _
      linarith only [hb]
    have hn : 0 ≤ thirdAngleBudget μ x g := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h := pow_le_pow_left₀ hn ht n
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (s:=Finset.univ)
      (fun j _ => pow_nonneg (hnon j g) n) (Finset.mem_univ i)) (by positivity))
  have hn (g : Field d N) : 0 ≤ thirdAngleBudget μ x g := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hs := (integrable_finset_sum Finset.univ (fun i _ => hi i)).const_mul ((432:ℝ)^n)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => pow_nonneg (hn g) n)
    hs (Filter.Eventually.of_forall hp)).trans
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hF i)

end
end RFHeisenberg
