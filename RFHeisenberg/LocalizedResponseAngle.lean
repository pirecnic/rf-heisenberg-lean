import RFHeisenberg.LocalizedHigherResponse

/-! The exponential localization estimate holds simultaneously in angle,
and for each fixed angular derivative. Sampling commutes with the exact
conditional average over the unread physical field. -/
namespace RFHeisenberg
open MeasureTheory Real MvPolynomial
noncomputable section
variable {d N : ℕ}

theorem higherReadError_continuous {j : ℕ} (hj : j=3 ∨ j=4) (μ s : ℝ) (x : Site d N) (r : ℕ) :
    Continuous (higherReadError j μ s x r) := by
  obtain ⟨P,_,h⟩ := higherReadError_polynomial hj μ s x r
  rw [show higherReadError j μ s x r = evalField P from (funext h).symm]
  exact P.continuous_eval.comp (continuous_pi (fun i => (continuous_apply i.2).comp (continuous_apply i.1)))

theorem higherReadError_interpolation {j : ℕ} (hj : j=3 ∨ j=4) (μ : ℝ) (x : Site d N)
    (r : ℕ) (g : Field d N) (s : ℝ) : higherReadError j μ s x r g =
      ∑ i : Fin (j+1), higherReadError j μ (angularNode i) x r g*angularCardinal j i s := by
  let ν := squareFieldLaw (Site d N) 1
  have hc : Continuous (fun h => readBallField x r g h) := by
    apply continuous_pi
    intro y
    by_cases hy : responseRadius x y≤r
    · simpa only [readBallField,if_pos hy] using (continuous_const : Continuous (fun _ : Field d N => g y))
    · simpa only [readBallField,if_neg hy] using (continuous_apply y : Continuous (fun h : Field d N => h y))
  have hI (i : Fin (j+1)) : Integrable (fun h => physicalResponseOfOrder (readBallField x r g h) μ (angularNode i) j x *
      angularCardinal j i s) ν := integrable_continuous_square (by norm_num)
    (((fixedResponse_continuous hj μ (angularNode i) x).comp hc).mul continuous_const)
  unfold higherReadError
  conv_lhs =>
    rw [physical_response_interpolation hj g μ x s]
    enter [2,2,h]
    rw [physical_response_interpolation hj (readBallField x r g h) μ x s]
  rw [integral_finset_sum _ (fun i _ => hI i)]
  simp only [integral_mul_const,sub_mul,Finset.sum_sub_distrib]
  rfl

def higherReadAmplitude (j : ℕ) (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) :=
  ∑ i : Fin (j+1), |exp (μ/256*r)*higherReadError j μ (angularNode i) x r g|

theorem higherReadAmplitude_continuous {j : ℕ} (hj : j=3 ∨ j=4) (μ : ℝ) (x : Site d N) (r : ℕ) :
    Continuous (higherReadAmplitude j μ x r) :=
  continuous_finset_sum _ (fun i _ => (continuous_const.mul (higherReadError_continuous hj μ (angularNode i) x r)).abs)

theorem higherRead_derivative_bound {j : ℕ} (hj : j=3 ∨ j=4) (b : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {d N : ℕ} (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ),
      exp (μ/256*r)*|iteratedDeriv b (fun a => higherReadError j μ a x r g) s| ≤
        C*higherReadAmplitude j μ x r g := by
  obtain ⟨C,hC,H⟩ := angular_samples_deriv (n:=j) b
  refine ⟨C,hC,?_⟩
  intro d N μ x r g s
  have h := H (fun a => higherReadError j μ a x r g) (higherReadError_interpolation hj μ x r g) s
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq
  simp only [higherReadAmplitude,abs_mul,abs_of_pos (exp_pos _),←Finset.mul_sum,mul_left_comm]

theorem higherReadAmplitude_moment (d j : ℕ) (hd : 5≤d) (hj : j=3 ∨ j=4) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N →
      ∀ (x : Site d N) (r : ℕ),
        (∫ g, (higherReadAmplitude j μ x r g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  classical
  let n := 2*v+2
  obtain ⟨A,hA,H⟩ := higherReadError_even_moment d j hd hj v
  let m : ℝ := j+1
  have hm : 0≤m := by dsimp [m];positivity
  refine ⟨m^n*(m*A),by positivity,?_⟩
  intro N μ hμ h₁ hN x r
  let F (i : Fin (j+1)) (g : Field d N) := |exp (μ/256*r)*higherReadError j μ (angularNode i) x r g|
  let ν := squareFieldLaw (Site d N) 1
  have hi (i) : Integrable (fun g => (F i g)^n) ν := integrable_continuous_square (by norm_num)
    ((continuous_const.mul (higherReadError_continuous hj μ (angularNode i) x r)).abs.pow n)
  have hF (i) : (∫ g, (F i g)^n ∂ν) ≤ A := by
    have he (u : ℝ) : |u|^n=u^n := by
      rw [show n=2*(v+1) by dsimp [n];omega,pow_mul,pow_mul,sq_abs]
    simpa only [F,he] using H hμ h₁ hN (angularNode i) x r
  have hb (g) : (higherReadAmplitude j μ x r g)^n ≤ m^n*∑ i, (F i g)^n := by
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
