import RFHeisenberg.FourthAngularInterpolation
import RFHeisenberg.PhysicalFourthMoments

/-! A measurable same-sample bound for every angle and each chosen angular
derivative of the actual cubic and centered quartic, uniform on physical boxes. -/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

def responseSampleSum (j : ℕ) (μ : ℝ) (x : Site d N) (g : Field d N) :=
  ∑ i : Fin (j+1), |physicalResponseOfOrder g μ (angularNode i) j x|

theorem physical_response_interpolation {j : ℕ} (hj : j=3 ∨ j=4) (g : Field d N) (μ : ℝ)
    (x : Site d N) (s : ℝ) :
    physicalResponseOfOrder g μ s j x = ∑ i : Fin (j+1),
      physicalResponseOfOrder g μ (angularNode i) j x*angularCardinal j i s := by
  rcases hj with rfl|rfl
  · obtain ⟨P,hP,h⟩ := angular_cubic_form g μ x
    simpa only [h,physicalResponseOfOrder] using angular_interpolation P hP s
  · exact centered_fourth_angular_interpolation g μ x s

theorem physical_response_sample_bound {j : ℕ} (hj : j=3 ∨ j=4) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {d N : ℕ} (g : Field d N) (μ : ℝ) (x : Site d N) (s : ℝ),
    |iteratedDeriv v (fun a => physicalResponseOfOrder g μ a j x) s| ≤ C*responseSampleSum j μ x g := by
  obtain ⟨C,hC,H⟩ := angular_samples_deriv (n:=j) v
  exact ⟨C,hC,fun g μ x s => H _ (physical_response_interpolation hj g μ x) s⟩

theorem fixedResponse_continuous {j : ℕ} (hj : j=3 ∨ j=4) (μ s : ℝ) (x : Site d N) :
    Continuous (fun g : Field d N => physicalResponseOfOrder g μ s j x) := by
  rcases hj with rfl|rfl
  · exact third_value_continuous μ s x
  · obtain ⟨P,_,h⟩ := centered_fourth_polynomial μ s x
    change Continuous (fun g => centeredAngularFourth g μ s x)
    simp only [←h,evalField,MvPolynomial.eval_eq'];fun_prop

theorem responseSampleSum_continuous {j : ℕ} (hj : j=3 ∨ j=4) (μ : ℝ) (x : Site d N) :
    Continuous (responseSampleSum j μ x) :=
  continuous_finset_sum _ (fun i _ => (fixedResponse_continuous hj μ (angularNode i) x).abs)

theorem responseSampleSum_moment (d : ℕ) (hd : 5≤d) (j v : ℕ) (hj : j=3 ∨ j=4) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ x : Site d N,
      (∫ g, (responseSampleSum j μ x g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  classical
  let n := 2*v+2
  have H : ∃ A : ℝ, 0≤A ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (s : ℝ) (x : Site d N), (∫ g, (physicalResponseOfOrder g μ s j x)^n ∂squareFieldLaw (Site d N) 1) ≤ A := by
    rcases hj with rfl|rfl
    · exact physical_third_even_moments d hd v
    · exact physical_fourth_even_moments d hd v
  obtain ⟨A,hA,H⟩ := H
  let m : ℝ := j+1
  have hm : 0≤m := by dsimp [m];positivity
  refine ⟨m^n*(m*A),by positivity,?_⟩
  intro N μ hμ h₁ hN x
  let F (i : Fin (j+1)) (g : Field d N) := |physicalResponseOfOrder g μ (angularNode i) j x|
  let ν := squareFieldLaw (Site d N) 1
  have hi (i) : Integrable (fun g => (F i g)^n) ν :=
    integrable_continuous_square (by norm_num) ((fixedResponse_continuous hj μ (angularNode i) x).abs.pow n)
  have hF (i) : (∫ g, (F i g)^n ∂ν) ≤ A := by
    have he (u : ℝ) : |u|^n=u^n := by
      rw [show n=2*(v+1) by dsimp [n];omega,pow_mul,pow_mul,sq_abs]
    simpa only [F,he] using H hμ h₁ hN (angularNode i) x
  have hb (g) : (responseSampleSum j μ x g)^n ≤ m^n*∑ i, (F i g)^n := by
    obtain ⟨i,_,hh⟩ := Finset.exists_max_image Finset.univ (fun i => F i g) Finset.univ_nonempty
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun l hl => hh l hl)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
    have hu := pow_le_pow_left₀ (Finset.sum_nonneg (s:=Finset.univ) fun l _ => abs_nonneg _) hs n
    rw [mul_pow] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (s:=Finset.univ)
      (fun k _ => pow_nonneg (show 0≤F k g from abs_nonneg _) n) (Finset.mem_univ i)) (pow_nonneg hm _))
  have hs := (integrable_finset_sum Finset.univ (fun i _ => hi i)).const_mul (m^n)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall
    (fun g => pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) n)) hs (Filter.Eventually.of_forall hb)).trans
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm _)
  simpa [m] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hF i)

end
end RFHeisenberg
