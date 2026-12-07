import RFHeisenberg.WalkFourier

/-! # Heat damping for lattice difference multipliers

On the Fourier torus a signed lattice displacement contributes a unit
complex character. The heat symbol absorbs one or two difference factors,
including two factors in the same coordinate. Real exponential tilting
adds a term proportional to the absolute tilt.
-/

namespace RFHeisenberg.KilledWalk
open Real
noncomputable section
attribute [local instance] Real.fact_zero_lt_one

/-- One complex difference on the unit circle spends one Gaussian factor. -/
theorem unitDifference_heat_bound {w : ℂ} (hw : ‖w‖ = 1) {τ : ℝ} (hτ : 0 < τ) :
    ‖w-1‖ * exp (-τ*(1-w.re)) ≤ 1 / √τ := by
  let q := 1 - w.re
  have hq : 0 ≤ q := sub_nonneg.mpr ((le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans_eq hw))
  have hdiff : ‖w-1‖^2 = 2*q := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq w,hw]
    simp [q]
    ring
  have hx : 2*τ*q ≤ exp (2*τ*q) := by linarith only [Real.add_one_le_exp (2*τ*q)]
  have hh : ‖w-1‖*√τ ≤ exp (τ*q) := by
    have hs : (‖w-1‖*√τ)^2 ≤ (exp (τ*q))^2 := by
      rw [mul_pow,hdiff,Real.sq_sqrt hτ.le,pow_two,← Real.exp_add,show τ*q+τ*q=2*τ*q by ring]
      linarith
    nlinarith only [hs,exp_pos (τ*q),mul_nonneg (norm_nonneg (w-1)) (sqrt_nonneg τ)]
  apply (le_div_iff₀ (sqrt_pos.mpr hτ)).mpr
  change ‖w-1‖ * exp (-τ*q) * √τ ≤ 1
  rw [neg_mul,Real.exp_neg,mul_right_comm,← div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr hh

/-- Forward and backward characters on the actual torus obey the same bound. -/
theorem heatMultiplier_first (n : ℤ) (θ : UnitAddCircle) {τ : ℝ} (hτ : 0 < τ) :
    ‖fourier n θ - 1‖ * exp (-τ*(1-(fourier n θ).re)) ≤ 1 / √τ :=
  unitDifference_heat_bound (Circle.norm_coe _) hτ

/-- Two lattice differences can spend half the Gaussian exponent apiece.
The characters and coordinates may coincide. -/
theorem heatMultiplier_second (n m : ℤ) (θ φ : UnitAddCircle) {τ : ℝ} (hτ : 0 < τ) :
    ‖fourier n θ - 1‖ * ‖fourier m φ - 1‖ *
      exp (-(τ/2)*((1-(fourier n θ).re)+(1-(fourier m φ).re))) ≤ 2/τ := by
  have half : 0 < τ/2 := by positivity
  have h := mul_le_mul (heatMultiplier_first n θ half) (heatMultiplier_first m φ half)
    (mul_nonneg (norm_nonneg _) (exp_pos _).le) (by positivity)
  rw [mul_add,exp_add]
  calc
    _ = (‖fourier n θ - 1‖ * exp (-(τ/2)*(1-(fourier n θ).re))) *
        (‖fourier m φ - 1‖ * exp (-(τ/2)*(1-(fourier m φ).re))) := by ring
    _ ≤ _ := h.trans_eq (by rw [div_mul_div_comm,one_mul,← sq,Real.sq_sqrt half.le]; ring)

/-- The tilted multiplier differs from the original by at most twice
the size of the real tilt, uniformly in the torus angle. -/
theorem unitDifference_tilted_heat_bound {w : ℂ} (hw : ‖w‖ = 1) {τ t : ℝ}
    (hτ : 0 < τ) (ht : |t| ≤ 1) :
    ‖(exp t : ℂ)*w - 1‖ * exp (-τ*(1-w.re)) ≤ 2*|t| + 1 / √τ := by
  have hq : 0 ≤ 1-w.re := sub_nonneg.mpr ((le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans_eq hw))
  have he : exp (-τ*(1-w.re)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq)
  have hdiff : ‖(exp t : ℂ)*w - 1‖ ≤ 2*|t| + ‖w-1‖ := by
    rw [show (exp t : ℂ)*w-1 = (((exp t - 1 : ℝ) : ℂ)*w)+(w-1) by push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add_right (Real.abs_exp_sub_one_le ht) _
  apply (mul_le_mul_of_nonneg_right hdiff (exp_pos _).le).trans
  rw [add_mul]
  exact add_le_add (mul_le_of_le_one_right (by positivity) he) (unitDifference_heat_bound hw hτ)

theorem heatMultiplier_tilted_first (n : ℤ) (θ : UnitAddCircle) {τ t : ℝ}
    (hτ : 0 < τ) (ht : |t| ≤ 1) :
    ‖(exp t : ℂ)*fourier n θ - 1‖ * exp (-τ*(1-(fourier n θ).re)) ≤ 2*|t| + 1 / √τ :=
  unitDifference_tilted_heat_bound (Circle.norm_coe _) hτ ht

/-- Two tilts may be chosen independently, including opposite signs. -/
theorem heatMultiplier_tilted_second (n m : ℤ) (θ φ : UnitAddCircle) {τ t s : ℝ}
    (hτ : 0 < τ) (ht : |t| ≤ 1) (hs : |s| ≤ 1) :
    ‖(exp t : ℂ)*fourier n θ - 1‖ * ‖(exp s : ℂ)*fourier m φ - 1‖ *
      exp (-(τ/2)*((1-(fourier n θ).re)+(1-(fourier m φ).re))) ≤
        (2*|t|+1/√(τ/2))*(2*|s|+1/√(τ/2)) := by
  have half : 0 < τ/2 := by positivity
  have h := mul_le_mul (heatMultiplier_tilted_first n θ half ht) (heatMultiplier_tilted_first m φ half hs)
    (mul_nonneg (norm_nonneg _) (exp_pos _).le) (by positivity)
  rw [mul_add,exp_add]
  calc
    _ = (‖(exp t : ℂ)*fourier n θ - 1‖ * exp (-(τ/2)*(1-(fourier n θ).re))) *
        (‖(exp s : ℂ)*fourier m φ - 1‖ * exp (-(τ/2)*(1-(fourier m φ).re))) := by ring
    _ ≤ _ := h

open UnitAddTorus
variable {d : ℕ}

private theorem shift_re (s : Direction d) (θ : UnitAddTorus (Fin d)) :
    (mFourier (-step 0 s) θ).re = (fourier 1 (θ s.1)).re := by
  obtain ⟨i,b⟩ := s
  have hp : step (0 : Grid d) (i,true) = Pi.single i 1 := by
    funext k
    by_cases he : k=i
    · subst k; simp [step]
    · simp [step,he]
  have hm : step (0 : Grid d) (i,false) = -(Pi.single i (1:ℤ)) := by
    funext k
    by_cases he : k=i
    · subst k; simp [step]
    · simp [step,he]
  cases b <;> simp [hp,hm,mFourier_neg,mFourier_single]

private theorem mass_shift_bound (s : Direction d) (θ : UnitAddTorus (Fin d)) :
    1-(mFourier (-step 0 s) θ).re ≤ ∑ i, (1-(fourier 1 (θ i)).re) := by
  rw [shift_re]
  apply Finset.single_le_sum (s := Finset.univ) (f := fun i => 1-(fourier 1 (θ i)).re) _ (Finset.mem_univ s.1)
  intro i _
  exact sub_nonneg.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)))

private theorem step_abs_le_one (s : Direction d) (j : Fin d) :
    |((step (0 : Grid d) s j : ℤ) : ℝ)| ≤ 1 := by
  obtain ⟨i,b⟩ := s
  by_cases he : j=i
  · subst j; cases b <;> simp [step]
  · simp [step,he]

private theorem tilted_step_heat_bound (j : Fin d) (s : Direction d) (θ : UnitAddTorus (Fin d))
    {τ t : ℝ} (hτ : 0 < τ) (ht : |t| ≤ 1) :
    ‖(exp (-t*(step 0 s j : ℝ)) : ℂ)*mFourier (-step 0 s) θ-1‖ *
      exp (-τ*(1-(mFourier (-step 0 s) θ).re)) ≤ 2*|t|+1/√τ := by
  have h : |-t*(step 0 s j : ℝ)| ≤ |t| := by
    rw [abs_mul,abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (step_abs_le_one s j)
  apply (unitDifference_tilted_heat_bound (w := mFourier (-step 0 s) θ)
    (by simp [mFourier, norm_prod]) hτ (h.trans ht)).trans
  linarith

/-- One physical coordinate difference, leaving half of the full torus
heat exponent for integration in all dimensions. -/
theorem heatMultiplier_axis_first (j : Fin d) (s : Direction d) (θ : UnitAddTorus (Fin d))
    {τ t : ℝ} (hτ : 0 < τ) (ht : |t| ≤ 1) :
    let Q := ∑ i, (1-(fourier 1 (θ i)).re)
    ‖(exp (-t*(step 0 s j : ℝ)) : ℂ)*mFourier (-step 0 s) θ-1‖ * exp (-(2*τ)*Q) ≤
      (2*|t|+1/√τ)*exp (-τ*Q) := by
  let Q := ∑ i, (1-(fourier 1 (θ i)).re)
  let q := 1-(mFourier (-step 0 s) θ).re
  let M := ‖(exp (-t*(step 0 s j : ℝ)) : ℂ)*mFourier (-step 0 s) θ-1‖
  change M*exp (-(2*τ)*Q) ≤ _
  have h := mul_le_mul_of_nonneg_left (mass_shift_bound s θ) hτ.le
  calc
    _ ≤ M*(exp (-τ*q)*exp (-τ*Q)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← exp_add]
      apply exp_le_exp.mpr
      change τ*q ≤ τ*Q at h
      linarith
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tilted_step_heat_bound j s θ hτ ht) (exp_pos _).le

/-- Two physical coordinate differences, allowing coincident axes or opposed
orientations, retain the same full Gaussian factor. -/
theorem heatMultiplier_axis_second (j : Fin d) (s u : Direction d) (θ : UnitAddTorus (Fin d))
    {τ t : ℝ} (hτ : 0 < τ) (ht : |t| ≤ 1) :
    let Q := ∑ i, (1-(fourier 1 (θ i)).re)
    ‖(exp (-t*(step 0 s j : ℝ)) : ℂ)*mFourier (-step 0 s) θ-1‖ *
      ‖(exp (-t*(step 0 u j : ℝ)) : ℂ)*mFourier (-step 0 u) θ-1‖ * exp (-(2*τ)*Q) ≤
      (2*|t|+1/√(τ/2))^2 * exp (-τ*Q) := by
  let Q := ∑ i, (1-(fourier 1 (θ i)).re)
  let q (v : Direction d) := 1-(mFourier (-step 0 v) θ).re
  let M (v : Direction d) := ‖(exp (-t*(step 0 v j : ℝ)) : ℂ)*mFourier (-step 0 v) θ-1‖
  have half : 0 < τ/2 := by positivity
  have h (v : Direction d) : (τ/2)*q v ≤ (τ/2)*Q :=
    mul_le_mul_of_nonneg_left (mass_shift_bound v θ) half.le
  change M s*M u*exp (-(2*τ)*Q) ≤ _
  calc
    _ ≤ M s*M u * ((exp (-(τ/2)*q s)*exp (-(τ/2)*q u))*exp (-τ*Q)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [← exp_add,← exp_add]
      apply exp_le_exp.mpr
      linarith only [h s,h u]
    _ = ((M s*exp (-(τ/2)*q s))*(M u*exp (-(τ/2)*q u)))*exp (-τ*Q) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [sq]
      exact mul_le_mul (tilted_step_heat_bound j s θ half ht) (tilted_step_heat_bound j u θ half ht)
        (mul_nonneg (norm_nonneg _) (exp_pos _).le) (by positivity)

end
end RFHeisenberg.KilledWalk
