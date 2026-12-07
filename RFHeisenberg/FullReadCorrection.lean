import RFHeisenberg.LowReadMoments
import RFHeisenberg.LocalizedAngularMap

/-! Conditional localization of the complete quartic angular substitution at
one physical site, with an angular derivative on the very same sample. -/
namespace RFHeisenberg
open Real MeasureTheory
noncomputable section
variable {d N : ℕ}

private theorem all_derivative (j b : ℕ) (hj : 1≤j ∧ j≤4) :
    ∃ C : ℝ, 0≤C ∧ ∀ {d N : ℕ}, 5≤d → ∀ (μ : ℝ) (x : Site d N) (r : ℕ) (g : Field d N) (s : ℝ),
      exp (μ/256*r)*|iteratedDeriv b (fun a => higherReadError j μ a x r g) s| ≤ C*higherReadAmplitude j μ x r g := by
  rcases (show (j=1 ∨ j=2) ∨ j=3 ∨ j=4 by omega) with h|h
  · exact lowRead_derivative_bound h b
  · obtain ⟨C,hC,H⟩ := higherRead_derivative_bound h b
    exact ⟨C,hC,fun _ => H⟩

private theorem read_diffable (hd : 5≤d) (j : ℕ) (hj : 1≤j ∧ j≤4) (μ : ℝ) (x : Site d N)
    (r : ℕ) (g : Field d N) : Differentiable ℝ (fun s => higherReadError j μ s x r g) := by
  have h (s) : higherReadError j μ s x r g=∑ i : Fin (j+1),
      higherReadError j μ (angularNode i) x r g*angularCardinal j i s := by
    rcases (show (j=1 ∨ j=2) ∨ j=3 ∨ j=4 by omega) with h|h
    · exact lowRead_interpolation hd h μ x r g s
    · exact higherReadError_interpolation h μ x r g s
  rw [funext h]
  exact Differentiable.fun_sum (fun i _ => ((angularCardinal_smooth j i (v:=1)).differentiable (by norm_num)).const_mul _)

theorem raw_minus_localAngle_eq (hd : 5≤d) (μ t : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) (s : ℝ) :
    rawAngleCorrection μ t x g s-localAngleCorrection μ t r x g s =
      ∑ i : Fin 4, t^(i.val+1)*higherReadError (i.val+1) μ s x r g := by
  let ν := squareFieldLaw (Site d N) 1
  let F (i : Fin 4) (h : Field d N) := physicalResponseOfOrder (readBallField x r g h) μ s (i.val+1) x
  have he (h : Field d N) : rawAngleCorrection μ t x h s =
      ∑ i : Fin 4, t^(i.val+1)*physicalResponseOfOrder h μ s (i.val+1) x := by
    simp [rawAngleCorrection,quarticAngleAt,quarticAngleValue,Fin.sum_univ_four,physicalResponseOfOrder,add_assoc]
  have hr : Continuous (readBallField x r g) := by
    apply continuous_pi
    intro y;by_cases hy : responseRadius x y≤r <;> simp [readBallField,hy,continuous_const,continuous_apply]
  have hf (i : Fin 4) : Continuous (F i) := by
    rcases (show (i.val+1=1 ∨ i.val+1=2) ∨ i.val+1=3 ∨ i.val+1=4 by omega) with h|h
    · exact (lowResponse_field_cont hd h μ s x).comp hr
    · exact (fixedResponse_continuous h μ s x).comp hr
  simp only [localAngleCorrection,he,higherReadError]
  rw [integral_finset_sum _ (fun i _ => (integrable_continuous_square (by norm_num) (hf i)).const_mul _)]
  simp only [integral_const_mul,mul_sub,Finset.sum_sub_distrib]
  rfl

theorem full_read_correction_error (d : ℕ) (hd : 5≤d) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ g s, |rawAngleCorrection μ t x g s-localAngleCorrection μ t r x g s| ≤ t*exp (-(μ/256*r))*Y g ∧
        |deriv (rawAngleCorrection μ t x g) s-deriv (localAngleCorrection μ t r x g) s| ≤ t*exp (-(μ/256*r))*Y g) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  let n := 2*v+2
  have hn : 0<n := by dsimp [n];omega
  let j (i : Fin 4) := i.val+1
  have hj (i) : 1≤j i ∧ j i≤4 := by dsimp [j];omega
  choose a ha h₀ using fun i => all_derivative (j i) 0 (hj i)
  choose b hb h₁ using fun i => all_derivative (j i) 1 (hj i)
  choose k hk H using fun i => allReadAmplitude_moment d (j i) hd (hj i).1 (hj i).2 v
  let c (i) := a i+b i
  let K (i) := max 1 (k i)
  have hK (i) : 1≤K i := le_max_left .. 
  have hK₀ i := zero_le_one.trans (hK i)
  have hc (i) : 0≤c i := add_nonneg (ha i) (hb i)
  refine ⟨(∑ i, c i*K i)^n,pow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hK₀ i)) _,?_⟩
  intro N μ t hm hμ hN ht ht₁ r x
  let F (i : Fin 4) (g : Field d N) := higherReadAmplitude (j i) μ x r g
  let f (i : Fin 4) (g : Field d N) (a : ℝ) := higherReadError (j i) μ a x r g
  let θ := μ/256*r
  have hF₀ i g : 0≤F i g := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hF i : Continuous (F i) := continuous_finset_sum _ (fun z _ =>
    (continuous_const.mul (allRead_cont d (j i) hd (hj i).1 (hj i).2 μ (angularNode z) x r)).abs)
  let Y (g : Field d N) := ∑ i, c i*F i g
  refine ⟨Y,continuous_finset_sum _ (fun i _ => continuous_const.mul (hF i)),
    fun g => Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (hF₀ i g)),?_,?_⟩
  · intro g s
    have term (i : Fin 4) {u : ℝ} (hu : exp θ*|u|≤c i*F i g) :
        |t^(j i)*u| ≤ (t*exp (-θ))*(c i*F i g) := by
      have hu' := mul_le_mul_of_nonneg_left hu (exp_pos (-θ)).le
      rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul] at hu'
      rw [abs_mul,abs_of_nonneg (pow_nonneg ht _),mul_assoc]
      exact mul_le_mul (by simpa only [pow_one] using pow_le_pow_of_le_one ht ht₁ (hj i).1)
        hu' (abs_nonneg _) ht
    have p (i) := term i ((show exp θ*|f i g s|≤a i*F i g from by
      simpa only [iteratedDeriv_zero] using h₀ i hd μ x r g s).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hb i)) (hF₀ i g)))
    have p' (i) := term i ((show exp θ*|deriv (f i g) s|≤b i*F i g from by
      simpa only [iteratedDeriv_one] using h₁ i hd μ x r g s).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (ha i)) (hF₀ i g)))
    have id := raw_minus_localAngle_eq hd μ t r x g
    have hder := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
      ((read_diffable hd (j i) (hj i) μ x r g s).hasDerivAt).const_mul (t^j i))
    have diff := ((rawAngleCorrection_angle_differentiable (by omega : 0<d) μ t g x s).hasDerivAt.sub
      (((localAngleCorrection_C1 (by omega) μ t r x g).differentiable (by norm_num) s).hasDerivAt))
    have he : deriv (rawAngleCorrection μ t x g) s-deriv (localAngleCorrection μ t r x g) s =
        ∑ i, t^j i*deriv (f i g) s := by
      change HasDerivAt (fun a => rawAngleCorrection μ t x g a-localAngleCorrection μ t r x g a) _ s at diff
      rw [funext id] at diff
      exact diff.unique hder
    rw [id s,he]
    constructor
    · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => p i)).trans_eq (Finset.mul_sum ..).symm)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => p' i)).trans_eq (Finset.mul_sum ..).symm)
  · apply moment_sum_le _ n hn (fun i g => c i*F i g) (fun i => c i*K i)
      (fun i => mul_nonneg (hc i) (hK₀ i)) (fun i g => mul_nonneg (hc i) (hF₀ i g))
      (fun i => integrable_continuous_square (by norm_num) ((continuous_const.mul (hF i)).pow n))
    intro i
    simp only [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((H i hm hμ hN x r).trans ((le_max_right 1 _).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (hK i) hn))) (pow_nonneg (hc i) n)

end
end RFHeisenberg
