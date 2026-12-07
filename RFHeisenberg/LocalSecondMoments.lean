import RFHeisenberg.LocalSecondKernel
import RFHeisenberg.HarmonicMomentTransfer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Moment bounds for the conditioned quadratic response -/

namespace RFHeisenberg
open Real MeasureTheory ProbabilityTheory
noncomputable section
variable {d N : ℕ}

def scaledSecondError (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ) :=
  exp (μ*(r/2 : ℕ)/8)*((pinnedAngularJet g μ s).second x-localSecondResponse μ x r g s)

theorem scaledSecondError_sum (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ) :
    scaledSecondError μ x r g s =
      ∑ u, (-(exp (μ*(r/2 : ℕ)/8)*omittedSecondWeight μ x r u))*pairTerm s u.1 u.2 g := by
  simp only [scaledSecondError,secondResponse_residual,mul_neg,Finset.mul_sum,neg_mul,
    ← Finset.sum_neg_distrib,mul_assoc]

theorem scaledSecondError_polynomial (μ : ℝ) (x : Site d N) (r : ℕ) (s : ℝ) :
    ∃ P : MvPolynomial (Site d N × Fin 2) ℝ, P.IsHomogeneous 2 ∧
    ∀ g : Field d N, evalField P g = scaledSecondError μ x r g s := by
  obtain ⟨P,hP,he⟩ := exists_homogeneous_pair_sum s (fun u =>
    -(exp (μ*(r/2 : ℕ)/8)*omittedSecondWeight μ x r u))
  exact ⟨P,hP,fun g => (he g).trans (scaledSecondError_sum μ x r g s).symm⟩

theorem scaledSecondError_continuous (μ : ℝ) (x : Site d N) (r : ℕ) (s : ℝ) :
    Continuous (fun g => scaledSecondError μ x r g s) := by
  obtain ⟨P,_,he⟩ := scaledSecondError_polynomial μ x r s
  simp only [← he,evalField,MvPolynomial.eval_eq']
  fun_prop

theorem scaledSecondError_even_moment (d : ℕ) (hd : 5 ≤ d) (v : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → ∀ (x : Site d N) (r : ℕ) (s : ℝ),
      (∫ g, (scaledSecondError μ x r g s)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨K,hK,h⟩ := physical_second_local_L2 d hd
  have hρ := coordinateDamping_pos v
  refine ⟨((coordinateDamping v)⁻¹^4*K)^(v+1),by positivity,?_⟩
  intro N μ hp h₁ x r s
  obtain ⟨P,hP,he⟩ := scaledSecondError_polynomial μ x r s
  have ht := square_polynomial_even_moment P 2 hP.totalDegree_le (by decide) v
  dsimp only at ht
  simp_rw [he] at ht
  exact ht.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (h hp h₁ x r s) (by positivity)) _)

theorem scaledSecondError_harmonic (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ) :
    let f := scaledSecondError μ x r g
    f s = (f 0+f (π/2))/2+(f 0-f (π/2))/2*cos (2*s)+(2*f (π/4)-f 0-f (π/2))/2*sin (2*s) := by
  dsimp only
  simp only [scaledSecondError_sum]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have H := pairTerm_harmonic s g u.1 u.2
  dsimp only at H
  linear_combination (-(exp (μ*(r/2 : ℕ)/8)*omittedSecondWeight μ x r u))*H

theorem scaledSecondError_deriv_even_moment (d : ℕ) (hd : 5 ≤ d) (k v : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → ∀ (x : Site d N) (r : ℕ),
      let f := fun g : Field d N => (⨆ s : ℝ, |iteratedDeriv k (scaledSecondError μ x r g) s|)^(2*v+2)
      Integrable f (squareFieldLaw (Site d N) 1) ∧ (∫ g, f g ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨M,hM,h⟩ := scaledSecondError_even_moment d hd v
  refine ⟨3*(4*(2:ℝ)^k)^(2*v+2)*M,by positivity,?_⟩
  intro N μ hp h₁ x r
  apply harmonic_sample_moment _ _ k (2*v+2) M (scaledSecondError_harmonic μ x r)
    (fun s => (scaledSecondError_continuous μ x r s).measurable)
    (fun s => integrable_continuous_square (by norm_num) ((scaledSecondError_continuous μ x r s).abs.pow _))
  intro s
  have he (a : ℝ) : |a|^(2*v+2)=a^(2*v+2) := by
    rw [show 2*v+2=2*(v+1) by omega,pow_mul,pow_mul,sq_abs]
  simpa only [he] using h hp h₁ x r s

private theorem scale_sup {f : ℝ → ℝ} (hf : BddAbove (Set.range f)) {a : ℝ} (ha : 0<a) :
    (⨆ s, a*f s) = a*(⨆ s, f s) := by
  have hu (s) := mul_le_mul_of_nonneg_left (le_ciSup hf s) ha.le
  apply le_antisymm (ciSup_le hu)
  rw [mul_comm,← le_div_iff₀ ha]
  apply ciSup_le
  intro s
  exact (le_div_iff₀ ha).mpr (by simpa [mul_comm] using
    (le_ciSup ⟨_,Set.forall_mem_range.mpr hu⟩ s : a*f s ≤ ⨆ s, a*f s))

theorem secondError_derivative_scaling (μ : ℝ) (x : Site d N) (r k : ℕ) (g : Field d N) :
    (⨆ s : ℝ, |iteratedDeriv k (scaledSecondError μ x r g) s|) =
      exp (μ*(r/2 : ℕ)/8) * ⨆ s : ℝ, |iteratedDeriv k (fun u =>
        (pinnedAngularJet g μ u).second x - localSecondResponse μ x r g u) s| := by
  let a := exp (μ*(r/2 : ℕ)/8)
  let f := fun u => (pinnedAngularJet g μ u).second x-localSecondResponse μ x r g u
  let F := scaledSecondError μ x r g
  let A := (F 0+F (π/2))/2
  let B := (F 0-F (π/2))/2
  let C := (2*F (π/4)-F 0-F (π/2))/2
  have ha : 0<a := exp_pos _
  have hf (s) : F s = a*f s := rfl
  have he : f = fun s => A/a+B/a*cos (2*s)+C/a*sin (2*s) := by
    funext s
    have hh := scaledSecondError_harmonic μ x r g s
    change a*f s = A+B*cos (2*s)+C*sin (2*s) at hh
    field_simp [ha.ne']
    linarith only [hh]
  have hd (s : ℝ) : ContDiffAt ℝ k f s := by rw [he]; fun_prop
  have hsup : BddAbove (Set.range (fun s => |iteratedDeriv k f s|)) := by
    rw [he,harmonic_deriv]
    refine ⟨|if k=0 then A/a else 0|+2^k*(|B/a|+|C/a|),Set.forall_mem_range.mpr ?_⟩
    intro s
    apply (abs_add_le ..).trans
    apply add_le_add_left
    rw [abs_mul,abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) k)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
  change (⨆ s : ℝ, |iteratedDeriv k (fun u => a*f u) s|) = a * _
  simp_rw [iteratedDeriv_const_mul (hd _) a,abs_mul,abs_of_pos ha]
  exact scale_sup hsup ha

/-- Unscaled, with its actual finite-radius read integral. Floor(r/2)
occurs because the two Green factors may each travel half of the radius. -/
theorem local_second_deriv_error_moment (d : ℕ) (hd : 5 ≤ d) (k v : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → ∀ (x : Site d N) (r : ℕ),
      let S := fun g : Field d N => ⨆ s : ℝ, |iteratedDeriv k (fun u =>
        (pinnedAngularJet g μ u).second x - localSecondResponse μ x r g u) s|
      let ν := squareFieldLaw (Site d N) 1
      Integrable (fun g => (S g)^(2*v+2)) ν ∧
      (∫ g, (S g)^(2*v+2) ∂ν) ≤ C*(exp (-(μ*(r/2 : ℕ)/8)))^(2*v+2) := by
  obtain ⟨C,hC,h⟩ := scaledSecondError_deriv_even_moment d hd k v
  refine ⟨C,hC,?_⟩
  intro N μ hp h₁ x r
  obtain ⟨hi,hb⟩ := h hp h₁ x r
  dsimp only at hi hb ⊢
  simp_rw [secondError_derivative_scaling,mul_pow] at hi hb
  rw [integral_const_mul] at hb
  let a := exp (μ*(r/2 : ℕ)/8)^(2*v+2)
  have ha : 0<a := pow_pos (exp_pos _) _
  refine ⟨?_,?_⟩
  · have H := hi.const_mul a⁻¹
    simpa only [← mul_assoc,show a⁻¹*exp (μ*(r/2 : ℕ)/8)^(2*v+2)=1 from inv_mul_cancel₀ ha.ne',one_mul] using H
  · rw [exp_neg,inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀ ha).mpr (by rwa [mul_comm])

end
end RFHeisenberg
