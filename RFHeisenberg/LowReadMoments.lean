import RFHeisenberg.LowReadInterpolation
import RFHeisenberg.LocalSecondMoments

/-! Common exponential weight for the two low-order physical read errors.
The half-radius in the quadratic kernel is rounded down even for odd radii. -/
namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

private theorem even_abs_pow (u : ℝ) (v : ℕ) : |u|^(2*v+2)=u^(2*v+2) := by
  rw [show 2*v+2=2*(v+1) by omega,pow_mul,pow_mul,sq_abs]

theorem low_first_read_scaled (d v : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → ∀ (s : ℝ) (x : Site d N) (r : ℕ),
      (∫ g, (exp (μ/256*r)*higherReadError 1 μ s x r g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  let n := 2*v+2
  obtain ⟨C,hC,H⟩ := local_first_deriv_sup_real_moment d hd (n:ℝ) (by positivity)
  refine ⟨C,hC.le,?_⟩
  intro N μ hm hμ s x r
  let a (g : Field d N) := firstAngularAmplitude μ x (readBallField x r 0 g)
  let ν := squareFieldLaw (Site d N) 1
  obtain ⟨hi,hM⟩ := H hm hμ x r 0
  dsimp only at hi hM
  simp_rw [firstResponse_residual,physical_first_deriv_sup,Real.rpow_natCast] at hi hM
  have he (g) : |higherReadError 1 μ s x r g|≤a g := by
    change |(pinnedAngularJet g μ s).first x-localFirstResponse μ x r g s|≤_
    rw [firstResponse_residual];exact physical_first_pointwise ..
  have hweight : exp (μ/256*r)≤exp (μ*r/8) := exp_le_exp.mpr (by
    have hr : 0≤μ*(r:ℝ) := mul_nonneg hm.le (Nat.cast_nonneg _)
    linarith only [hr])
  have hp (g) : (exp (μ/256*r)*higherReadError 1 μ s x r g)^n≤(exp (μ*r/8)*a g)^n := by
    rw [←even_abs_pow _ v,abs_mul,abs_of_pos (exp_pos _)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hweight (he g) (abs_nonneg _) (exp_pos _).le) n
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun g => by rw [←even_abs_pow _ v];positivity))
    hi (Filter.Eventually.of_forall hp)).trans hM

theorem low_second_read_scaled (d v : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → ∀ (s : ℝ) (x : Site d N) (r : ℕ),
      (∫ g, (exp (μ/256*r)*higherReadError 2 μ s x r g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  let n := 2*v+2
  obtain ⟨C,hC,H⟩ := scaledSecondError_even_moment d hd v
  refine ⟨(exp 1)^n*C,by positivity,?_⟩
  intro N μ hm hμ s x r
  let a := μ*(r/2 : ℕ)/8
  let k := exp (μ/256*r-a)
  have hr : (r:ℝ) ≤ 2*((r/2 : ℕ):ℝ)+1 := by exact_mod_cast (show r≤2*(r/2)+1 by omega)
  have he : μ/256*r-a≤1 := by
    dsimp [a]
    have h := mul_le_mul_of_nonneg_left hr hm.le
    have hpos : 0 ≤ μ*((r/2:ℕ):ℝ) := mul_nonneg hm.le (Nat.cast_nonneg _)
    linarith only [h,hμ,hpos]
  have hk : k≤exp 1 := exp_le_exp.mpr he
  have hk₀ : 0≤k := (exp_pos _).le
  have heq (g) : exp (μ/256*r)*higherReadError 2 μ s x r g = k*scaledSecondError μ x r g s := by
    change _ = exp (μ/256*r-a)*(exp a*higherReadError 2 μ s x r g)
    rw [←mul_assoc,←exp_add,sub_add_cancel]
  simp_rw [heq,mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul (pow_le_pow_left₀ hk₀ hk n) (H hm hμ x r s)
    (integral_nonneg (fun g => by rw [←even_abs_pow _ v];positivity)) (pow_nonneg (exp_pos _).le _)

theorem physical_read_scaled_moment (d j : ℕ) (hd : 5≤d) (h₁ : 1≤j) (h₄ : j≤4) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (s : ℝ) (x : Site d N) (r : ℕ),
      (∫ g, (exp (μ/256*r)*higherReadError j μ s x r g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|hj
  · obtain ⟨C,hC,H⟩ := low_first_read_scaled d v hd
    exact ⟨C,hC,fun hm hμ _ => H hm hμ⟩
  · obtain ⟨C,hC,H⟩ := low_second_read_scaled d v hd
    exact ⟨C,hC,fun hm hμ _ => H hm hμ⟩
  · exact higherReadError_even_moment d _ hd hj v

theorem allRead_cont (d j : ℕ) (hd : 5≤d) (h₁ : 1≤j) (h₄ : j≤4) {N : ℕ}
    (μ s : ℝ) (x : Site d N) (r : ℕ) : Continuous (higherReadError j μ s x r) := by
  rcases (show (j=1 ∨ j=2) ∨ j=3 ∨ j=4 by omega) with hj|hj
  · exact lowReadError_continuous hd hj μ s x r
  · exact higherReadError_continuous hj μ s x r

theorem allReadAmplitude_moment (d j : ℕ) (hd : 5≤d) (h₁ : 1≤j) (h₄ : j≤4) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (x : Site d N) (r : ℕ),
        (∫ g, (higherReadAmplitude j μ x r g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  let n := 2*v+2
  have hn : 0<n := by dsimp [n];omega
  obtain ⟨b,hb,H⟩ := physical_read_scaled_moment d j hd h₁ h₄ v
  let B := max 1 b
  have hB : 1≤B := le_max_left .. 
  have hbB : b≤B^n := (le_max_right 1 b).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hn)
  refine ⟨(((j+1:ℕ):ℝ)*B)^n,by have h := zero_le_one.trans hB; positivity,?_⟩
  intro N μ hm hμ hN x r
  let ν := squareFieldLaw (Site d N) 1
  let f (i : Fin (j+1)) (g : Field d N) := |exp (μ/256*r)*higherReadError j μ (angularNode i) x r g|
  have hi (i) : Continuous (f i) := (continuous_const.mul (allRead_cont d j hd h₁ h₄ μ (angularNode i) x r)).abs
  have hs := moment_sum_le ν n hn f (fun _ => B) (fun _ => zero_le_one.trans hB) (fun i g => abs_nonneg _)
    (fun i => integrable_continuous_square (by norm_num) ((hi i).pow n)) (fun i => by
      change (∫ g, |exp (μ/256*r)*higherReadError j μ (angularNode i) x r g|^(2*v+2) ∂ν)≤B^n
      simp only [even_abs_pow]
      exact (H hm hμ hN (angularNode i) x r).trans hbB)
  simpa only [higherReadAmplitude,f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hs

end
end RFHeisenberg
