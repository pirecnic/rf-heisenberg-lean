import RFHeisenberg.HeatMultiplier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exponential tilting of the unrestricted lattice walk

The massive full-lattice Green kernel is the resolvent series of the
physical signed-axis walk. A one-coordinate tilt has exact unnormalised
one-step moment `2d + 2(cosh λ - 1)`.
-/

namespace RFHeisenberg.KilledWalk
open Real
noncomputable section
variable {d N : ℕ}

def axisIncrement (j : Fin d) (s : Direction d) : ℝ :=
  if s.1 = j then (if s.2 then 1 else -1) else 0

private theorem step_coordinate (a : Grid d) (s : Direction d) (j : Fin d) :
    (step a s j : ℝ) = (a j : ℝ) + axisIncrement j s := by
  by_cases h : j = s.1
  · subst j
    cases s with
    | mk i b => cases b <;> simp [step,axisIncrement]
  · simp [step,axisIncrement,h,Ne.symm h]

/-- Unnormalised one-step moment in a single coordinate. -/
def axisTilt (d : ℕ) (t : ℝ) : ℝ := 2*d + 2*(cosh t-1)

private theorem axisTilt_sum (j : Fin d) (t : ℝ) :
    (∑ s : Direction d, exp (t*axisIncrement j s)) = axisTilt d t := by
  classical
  rw [Fintype.sum_prod_type]
  have h (i : Fin d) : (∑ b : Bool, exp (t*axisIncrement j (i,b))) =
      2 + (if i=j then 2*(cosh t-1) else 0) := by
    by_cases hi : i=j <;> simp [axisIncrement,hi,Real.cosh_eq]
    ring
  simp_rw [h]
  simp [Finset.sum_add_distrib,axisTilt,mul_comm]

private theorem tilted_word_sum (n : ℕ) (a : Grid d) (j : Fin d) (t : ℝ) :
    (∑ w : Word d n, exp (t * ((endpoint n w a j : ℝ) - a j))) = (axisTilt d t)^n := by
  induction n generalizing a with
  | zero => simp [Word,wordFintype,endpoint]
  | succ n ih =>
    change (∑ w : Direction d × Word d n, exp (t*((endpoint n w.2 (step a w.1) j : ℝ) - a j))) = _
    rw [Fintype.sum_prod_type,pow_succ',← axisTilt_sum j,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [axisTilt_sum j,← ih (step a s),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← exp_add,step_coordinate]
    congr 1
    ring

/-- Pointwise Chernoff bound for the actual number of `n`-step words ending
at the specified lattice site. The tilt may have either sign. -/
theorem freeCount_axis_tilt (n : ℕ) (a c : Grid d) (j : Fin d) (t : ℝ) :
    (freeCount n a c : ℝ) * exp (t * ((c j : ℝ) - a j)) ≤ (axisTilt d t)^n := by
  classical
  rw [← tilted_word_sum n a j t]
  let S := Finset.univ.filter (fun w : Word d n => endpoint n w a = c)
  calc
    _ = ∑ w ∈ S, exp (t * ((endpoint n w a j : ℝ) - a j)) := by
      have he (w) (hw : w ∈ S) : endpoint n w a = c := (Finset.mem_filter.mp hw).2
      rw [Finset.sum_congr rfl (fun w hw => by rw [he w hw]), Finset.sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (exp_pos _).le)

/-- The massive Green resolvent of the full nearest-neighbour lattice,
with squared mass `m` and `b = 2d + m`. -/
def latticeMassiveGreen (m : ℝ) (a c : Grid d) : ℝ :=
  (2*(d:ℝ)+m)⁻¹ * ∑' n : ℕ, (2*(d:ℝ)/(2*d+m))^n * freeProbability n a c

/-- Applying the infinite-lattice operator to the path series gives the
Kronecker source. Both orientations of each nearest-neighbour bond occur. -/
theorem latticeMassiveGreen_equation (hd : 0 < d) {m : ℝ} (hm : 0 < m) (a c : Grid d) :
    (2*(d:ℝ)+m)*latticeMassiveGreen m a c -
      ∑ s : Direction d, latticeMassiveGreen m (step a s) c = if a=c then 1 else 0 := by
  let b := 2*(d:ℝ)+m
  have hb : 0 < b := by dsimp [b]; positivity
  let W (a : Grid d) (n : ℕ) := (2*(d:ℝ)/b)^n * freeProbability n a c
  have hs (x) : Summable (W x) := massive_free_summable hd (by dsimp [b]; linarith) _ _
  have hw (x : Grid d) (n : ℕ) : W x n = (freeCount n x c : ℝ)/b^n := by
    dsimp [W,freeProbability]
    rw [div_pow]
    field_simp
  have hn (n : ℕ) : W a (n+1) = ∑ s : Direction d, b⁻¹*W (step a s) n := by
    simp_rw [hw]
    rw [freeCount_succ,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Nat.cast_sum,Nat.cast_add,Finset.sum_div,pow_succ]
    apply Finset.sum_congr rfl
    intro i _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have h₀ : W a 0 = (if a=c then 1 else 0) := by
    rw [hw,freeCount_zero]; split <;> simp
  change b*(b⁻¹*∑' n, W a n) - ∑ s : Direction d, b⁻¹*∑' n, W (step a s) n = _
  rw [← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul,(hs a).tsum_eq_zero_add,h₀]
  simp_rw [hn]
  rw [Summable.tsum_finsetSum (fun s _ => (hs (step a s)).mul_left b⁻¹)]
  simp_rw [tsum_mul_left]
  ring

/-- The killed physical Dirichlet inverse is bounded by this exact
full-lattice resolvent. -/
theorem pinnedMassive_le_latticeMassiveGreen (hd : 0 < d) {m : ℝ} (hm : 0 < m) (x y : Site d N) :
    (pinnedMassive d N (2*d+m))⁻¹ x y ≤ latticeMassiveGreen m (gridSite x) (gridSite y) := by
  have hh := massive_green_le_free_series (b := 2*d+m) hd (by linarith) x y
  change _ ≤ (2*(d:ℝ)+m)⁻¹ * _
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀' (show 0 < 2*(d:ℝ)+m by positivity)).mpr hh

/-- Exponential spatial decay of the full-lattice resolvent. The gap is
the exact distance between the tilted walk rate and the massive rate. -/
theorem latticeMassiveGreen_tilt (hd : 0 < d) {m t : ℝ} (hm : 0 < m)
    (hgap : 2*(cosh t-1) < m) (a c : Grid d) (j : Fin d) :
    latticeMassiveGreen m a c ≤ exp (-t * |(c j : ℝ) - a j|) / (m-2*(cosh t-1)) := by
  let b := 2*(d:ℝ)+m
  let M := axisTilt d t
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 ≤ M := by dsimp [M,axisTilt]; nlinarith [one_le_cosh t, Nat.cast_nonneg (α := ℝ) d]
  have hMb : M < b := by dsimp [b,M,axisTilt]; linarith
  have hr : M/b < 1 := (div_lt_one hb).mpr hMb
  let z := (c j : ℝ) - a j
  have he (n : ℕ) : (freeCount n a c : ℝ)*exp (t*|z|) ≤ M^n := by
    by_cases hz : 0 ≤ z
    · simpa only [abs_of_nonneg hz] using freeCount_axis_tilt n a c j t
    · rw [abs_of_neg (lt_of_not_ge hz),mul_neg,← neg_mul]
      simpa only [M,axisTilt,cosh_neg] using freeCount_axis_tilt n a c j (-t)
  have hw (n : ℕ) : (2*(d:ℝ)/b)^n * freeProbability n a c ≤ exp (-t*|z|)*(M/b)^n := by
    have hpos : (2*(d:ℝ))^n ≠ 0 := by positivity
    rw [freeProbability,div_pow,div_pow]
    have hh : (freeCount n a c : ℝ) ≤ exp (-t*|z|)*M^n := by
      rw [neg_mul,exp_neg,← div_eq_inv_mul]
      exact (le_div_iff₀ (exp_pos _)).mpr (he n)
    calc
      _ = (freeCount n a c : ℝ)/b^n := by field_simp
      _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hh (pow_nonneg hb.le _)
  have hs := (massive_free_summable hd (b := b) (by dsimp [b]; linarith) a c).tsum_le_tsum hw
    ((summable_geometric_of_lt_one (div_nonneg hM hb.le) hr).mul_left _)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (div_nonneg hM hb.le) hr] at hs
  calc
    _ ≤ b⁻¹ * (exp (-t*|z|)*(1-M/b)⁻¹) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hb.le)
    _ = _ := by
      have hne : b-M ≠ 0 := by linarith
      rw [show m-2*(cosh t-1) = b-M by dsimp [M,b,axisTilt]; ring]
      change b⁻¹ * (exp (-t*|z|)*(1-M/b)⁻¹) = exp (-t*|z|)/(b-M)
      field_simp [hb.ne',hne,ne_of_lt hr]

theorem cosh_half_mass {μ : ℝ} (hμ : 0 ≤ μ) (h₁ : μ ≤ 1) :
    2*(cosh (μ/2)-1) ≤ μ^2/2 := by
  let x := (μ/2)^2/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hu : x ≤ 1/2 := by dsimp [x]; nlinarith [mul_self_le_mul_self hμ h₁]
  have h := (cosh_le_exp_half_sq (μ/2)).trans
    (exp_bound_div_one_sub_of_interval hx (lt_of_le_of_lt hu (by norm_num)))
  have hh : 1/(1-x) ≤ 1+2*x := by
    apply (div_le_iff₀ (show 0 < 1-x by linarith)).mpr
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]
  dsimp [x] at h hh
  linarith only [h,hh]

/-- The mass-dependent correlation length is at most `2/μ` in the
supremum norm, uniformly in the dimension and in the finite-box size. -/
theorem latticeMassiveGreen_exponential (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) (h₁ : μ ≤ 1)
    (a c : Grid d) :
    latticeMassiveGreen (μ^2) a c ≤ 2*exp (-(μ/2)*‖fun j => (c j : ℝ) - a j‖)/μ^2 := by
  let z : Fin d → ℝ := fun j => (c j : ℝ) - a j
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |z j|)
    ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  have hn : ‖z‖ = |z j| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun i => hj i (Finset.mem_univ _)))
    (norm_le_pi_norm z j)
  have h2 := cosh_half_mass hμ.le h₁
  have hs := latticeMassiveGreen_tilt hd (sq_pos_of_pos hμ) (t := μ/2)
    (by linarith [sq_pos_of_pos hμ]) a c j
  change _ ≤ 2*exp (-(μ/2)*‖z‖)/μ^2
  rw [hn]
  apply hs.trans
  calc
    _ ≤ exp (-(μ/2)*|z j|)/(μ^2/2) := div_le_div_of_nonneg_left (exp_pos _).le
      (by positivity) (by linarith)
    _ = _ := by ring

private theorem exp_series (x : ℝ) : HasSum (fun n : ℕ => x^n/n.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

/-- Continuous-time full-lattice heat kernel for generator `adjacency - 2d I`.
Each oriented nearest-neighbour jump has rate one. -/
def latticeHeatKernel (τ : ℝ) (a c : Grid d) : ℝ :=
  exp (-(2*(d:ℝ))*τ) * ∑' n : ℕ, (τ^n/n.factorial)*(freeCount n a c : ℝ)

/-- The continuous-time kernel inherits the exact Chernoff exponent from the
physical random-walk words before summation over the Poisson clock. -/
theorem latticeHeatKernel_tilt {τ : ℝ} (hτ : 0 ≤ τ) (a c : Grid d) (j : Fin d) (t : ℝ) :
    latticeHeatKernel τ a c ≤ exp (-t*((c j : ℝ)-a j)+2*τ*(cosh t-1)) := by
  let M := axisTilt d t
  let z := (c j : ℝ)-a j
  have hM : 0 ≤ M := by dsimp [M,axisTilt]; nlinarith [one_le_cosh t,Nat.cast_nonneg (α := ℝ) d]
  have hb (n : ℕ) : (τ^n/n.factorial)*(freeCount n a c : ℝ) ≤
      exp (-t*z)*((τ*M)^n/n.factorial) := by
    have hn : (freeCount n a c : ℝ) ≤ exp (-t*z)*M^n := by
      rw [neg_mul,exp_neg,← div_eq_inv_mul]
      exact (le_div_iff₀ (exp_pos _)).mpr (freeCount_axis_tilt n a c j t)
    calc
      _ ≤ (τ^n/n.factorial)*(exp (-t*z)*M^n) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hg := (exp_series (τ*M)).mul_left (exp (-t*z))
  have hs := hg.summable.of_nonneg_of_le (fun n => by positivity) hb
  have hsum := hs.tsum_le_tsum hb hg.summable
  rw [hg.tsum_eq] at hsum
  calc
    _ ≤ exp (-(2*(d:ℝ))*τ) * (exp (-t*z)*exp (τ*M)) :=
      mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = _ := by
      rw [← exp_add,← exp_add]
      congr 1
      dsimp [M,axisTilt,z]
      ring

/-- Each coordinate has Gaussian decay up to distances of order time
and exponential decay beyond that scale. The rate is independent of dimension. -/
theorem latticeHeatKernel_gaussian {τ : ℝ} (hτ : 0 < τ) (a c : Grid d) (j : Fin d) :
    let r := |(c j : ℝ)-a j|
    latticeHeatKernel τ a c ≤ exp (-min (r^2/(8*τ)) (r/4)) := by
  let z := (c j : ℝ)-a j
  let r := |z|
  have hr : 0 ≤ r := abs_nonneg _
  have hs (t : ℝ) : latticeHeatKernel τ a c ≤ exp (-t*r + 2*τ*(cosh t-1)) := by
    by_cases hz : 0 ≤ z
    · simpa only [r, abs_of_nonneg hz] using latticeHeatKernel_tilt hτ.le a c j t
    · have hh := latticeHeatKernel_tilt hτ.le a c j (-t)
      simpa only [r,abs_of_neg (lt_of_not_ge hz),neg_neg,cosh_neg,neg_mul_neg] using hh
  change _ ≤ exp (-min (r^2/(8*τ)) (r/4))
  by_cases h : r ≤ 2*τ
  · let t := r/(4*τ)
    have ht : 0 ≤ t := div_nonneg hr (by positivity)
    have hsmall : 2*t ≤ 1 := by
      have hh : t ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 4*τ)).mpr (by linarith)
      linarith
    have hc := cosh_half_mass (by positivity : 0 ≤ 2*t) hsmall
    rw [show 2*t/2=t by ring] at hc
    apply (hs t).trans (exp_le_exp.mpr _)
    calc
      _ ≤ -t*r+τ*((2*t)^2/2) := by nlinarith [mul_le_mul_of_nonneg_left hc hτ.le]
      _ = -(r^2/(8*τ)) := by dsimp [t]; field_simp; ring
      _ ≤ _ := neg_le_neg (min_le_left _ _)
  · have hc := cosh_half_mass (μ := 1) (by norm_num) le_rfl
    apply (hs (1/2)).trans (exp_le_exp.mpr _)
    apply le_trans _ (neg_le_neg (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_left hc hτ.le]

open MeasureTheory UnitAddTorus Set
attribute [local instance] Real.fact_zero_lt_one

private def adjacencySymbol (θ : UnitAddTorus (Fin d)) : ℂ :=
  ∑ s : Direction d, mFourier (step 0 s) θ

private theorem norm_character (z : Grid d) (θ : UnitAddTorus (Fin d)) : ‖mFourier z θ‖ = 1 := by
  simp [mFourier, norm_prod]

private theorem symbol_pow (n : ℕ) (θ : UnitAddTorus (Fin d)) :
    adjacencySymbol θ ^ n = ∑ w : Word d n, mFourier (endpoint n w 0) θ := by
  induction n with
  | zero => simp [Word,wordFintype,endpoint,mFourier_zero]
  | succ n ih =>
    rw [pow_succ',ih]
    change adjacencySymbol θ * _ = ∑ w : Direction d × Word d n, mFourier (endpoint n w.2 (step 0 w.1)) θ
    rw [Fintype.sum_prod_type,adjacencySymbol,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [endpoint_translation n w (step 0 s),mFourier_add]

private theorem symbol_re (θ : UnitAddTorus (Fin d)) :
    (adjacencySymbol θ).re = 2*∑ j, (fourier 1 (θ j)).re := by
  rw [adjacencySymbol,Fintype.sum_prod_type,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hpos : step (0:Grid d) (i,true) = Pi.single i 1 := by
    funext k
    by_cases hk : k=i
    · subst k; simp [step]
    · simp [step,hk]
  have hneg : step (0:Grid d) (i,false) = -(Pi.single i (1:ℤ)) := by
    funext k
    by_cases hk : k=i
    · subst k; simp [step]
    · simp [step,hk]
  rw [Fintype.sum_bool,hpos,hneg,mFourier_neg,mFourier_single]
  simp
  ring

private theorem character_integral (z : Grid d) :
    (∫ θ, mFourier z θ ∂walkAngleLaw d) = if z = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) (0:Grid d) z
  simpa [ContinuousMap.inner_toLp,mFourier_zero,eq_comm,walkAngleLaw] using h

private theorem fourier_word_count (n : ℕ) (z : Grid d) :
    (∫ θ, mFourier (-z) θ * adjacencySymbol θ^n ∂walkAngleLaw d) = (freeCount n 0 z : ℂ) := by
  classical
  simp_rw [symbol_pow,Finset.mul_sum,← mFourier_add]
  rw [integral_finset_sum _ (fun w _ =>
    (mFourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [character_integral]
  simp only [freeCount,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply propext
  constructor
  · intro h
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg,add_comm]; exact h)
  · intro h
    simp [h]

/-- Fourier inversion for the Poissonized physical walk, at every
displacement of the full lattice. -/
theorem latticeHeatKernel_fourier {τ : ℝ} (hτ : 0 ≤ τ) (z : Grid d) :
    (latticeHeatKernel τ 0 z : ℂ) =
      (exp (-(2*(d:ℝ))*τ) : ℂ) * ∫ θ,
        mFourier (-z) θ * Complex.exp ((τ:ℂ)*adjacencySymbol θ) ∂walkAngleLaw d := by
  let F (n : ℕ) (θ : UnitAddTorus (Fin d)) :=
    mFourier (-z) θ * (((τ:ℂ)*adjacencySymbol θ)^n/n.factorial)
  have hcont : Continuous (adjacencySymbol (d := d)) :=
    continuous_finset_sum _ (fun s _ => (mFourier _).continuous)
  let b := 2*(d:ℝ)*τ
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hS (θ : UnitAddTorus (Fin d)) : ‖adjacencySymbol θ‖ ≤ 2*d := by
    calc
      _ ≤ ∑ s : Direction d, ‖mFourier (step 0 s) θ‖ := norm_sum_le _ _
      _ = _ := by simp [norm_character,Direction]; ring
  have hbound (n : ℕ) (θ : UnitAddTorus (Fin d)) : ‖F n θ‖ ≤ b^n/n.factorial := by
    simp only [F,norm_mul,norm_character,one_mul,norm_div,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hτ,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_left (hS θ) hτ]
  have hs := hasSum_integral_of_dominated_convergence (μ := walkAngleLaw d)
    (F := F) (f := fun θ => mFourier (-z) θ * Complex.exp ((τ:ℂ)*adjacencySymbol θ))
    (fun n _ => b^n/n.factorial)
    (fun n => (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall (fun _ => (exp_series b).summable)) (integrable_const _)
    (Filter.Eventually.of_forall (fun θ => by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp ℂ ((τ:ℂ)*adjacencySymbol θ)).mul_left _))
  have hi (n : ℕ) : (∫ θ, F n θ ∂walkAngleLaw d) = ((τ^n/n.factorial)*(freeCount n 0 z:ℝ) : ℝ) := by
    have he (θ) : F n θ = ((τ:ℂ)^n/n.factorial)*(mFourier (-z) θ * adjacencySymbol θ^n) := by
      simp only [F,mul_pow]; ring
    simp only [he,integral_const_mul,fourier_word_count]
    push_cast
    rfl
  simp_rw [hi] at hs
  rw [latticeHeatKernel, Complex.ofReal_mul, Complex.ofReal_tsum, hs.tsum_eq]

private def heatAngle (a : ℝ) (θ : UnitAddCircle) := exp (-a*(1-(fourier 1 θ).re))

private theorem heatAngle_integral {a : ℝ} (ha : 0 < a) :
    (∫ θ, heatAngle a θ ∂AddCircle.haarAddCircle) ≤ √(π/(8*a)) := by
  have hμ : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))
  rw [← hμ, ← UnitAddCircle.integral_preimage (-(1/2):ℝ)]
  have hG := integrable_exp_neg_mul_sq (by positivity : 0 < 8*a)
  calc
    _ ≤ ∫ x in Ioc (-(1/2):ℝ) (-(1/2)+1), exp (-(8*a)*x^2) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
        hG.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hcos : (fourier 1 (x:UnitAddCircle)).re = cos (2*π*x) := by
        rw [fourier_coe_apply]; simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
      rw [heatAngle,hcos]
      apply exp_le_exp.mpr
      have ht : |2*π*x| ≤ π := by
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hx.1.le),
          mul_nonneg pi_pos.le (sub_nonneg.mpr hx.2)]
      have hh := cos_le_one_sub_mul_cos_sq ht
      rw [show 2/π^2*(2*π*x)^2 = 8*x^2 by field_simp; ring] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh ha.le]
    _ ≤ ∫ x : ℝ, exp (-(8*a)*x^2) :=
      setIntegral_le_integral hG (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    _ = _ := integral_gaussian _

/-- Dimension-sharp on-diagonal and uniform-in-space heat-kernel smoothing. -/
theorem latticeHeatKernel_time_decay {τ : ℝ} (hτ : 0 < τ) (z : Grid d) :
    latticeHeatKernel τ 0 z ≤ (√(π/(16*τ)))^d := by
  have hn : 0 ≤ latticeHeatKernel τ 0 z := by unfold latticeHeatKernel; positivity
  have h := congrArg norm (latticeHeatKernel_fourier hτ.le z)
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,norm_mul,abs_of_pos (exp_pos _)] at h
  rw [h]
  let V := walkAngleLaw d
  calc
    _ ≤ exp (-(2*(d:ℝ))*τ) * ∫ θ, ‖mFourier (-z) θ * Complex.exp ((τ:ℂ)*adjacencySymbol θ)‖ ∂V :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (exp_pos _).le
    _ = ∫ θ, ∏ i, heatAngle (2*τ) (θ i) ∂V := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with θ
      simp only [norm_mul,norm_character,one_mul,Complex.norm_exp,Complex.re_ofReal_mul,
        symbol_re,heatAngle,← exp_add,← Real.exp_sum,mul_sub,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
      congr 1
      ring
    _ = (∫ θ, heatAngle (2*τ) θ ∂AddCircle.haarAddCircle)^d := by
      simpa only [V,walkAngleLaw,Fintype.card_fin] using integral_fintype_prod_eq_pow (ι := Fin d)
        (μ := AddCircle.haarAddCircle) (heatAngle (2*τ))
    _ ≤ _ := by
      apply pow_le_pow_left₀ (integral_nonneg (fun θ => (exp_pos _).le))
      simpa only [show 8*(2*τ) = 16*τ by ring] using heatAngle_integral (by positivity : 0 < 2*τ)

/-- Laplace transform of the physical continuous-time kernel. This
identifies the same Green function in the heat and discrete-walk forms. -/
theorem latticeMassiveGreen_laplace (hd : 0 < d) {m : ℝ} (hm : 0 < m) (a c : Grid d) :
    latticeMassiveGreen m a c =
      ∫ τ : ℝ in Ioi 0, exp (-m*τ)*latticeHeatKernel τ a c := by
  let b := 2*(d:ℝ)+m
  have hb : 0 < b := by dsimp [b]; positivity
  let F (n : ℕ) (τ : ℝ) := ((freeCount n a c : ℝ)/n.factorial)*(τ^n*exp (-(b*τ)))
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    apply Integrable.const_mul
    simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl hb
  have he (n : ℕ) : (∫ τ in Ioi 0, F n τ) = b⁻¹*((2*(d:ℝ)/b)^n*freeProbability n a c) := by
    have hg := integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) hb
    simp only [add_sub_cancel_right,Real.rpow_natCast,Real.rpow_add (by positivity : 0 < 1/b),
      Real.rpow_one,Real.Gamma_nat_eq_factorial] at hg
    change (∫ τ in Ioi 0, ((freeCount n a c : ℝ)/n.factorial)*(τ^n*exp (-(b*τ)))) = _
    rw [integral_const_mul,hg,freeProbability]
    simp only [div_pow,one_pow]
    have hd' : (2*(d:ℝ)) ≠ 0 := by positivity
    field_simp
  have hs := (massive_free_summable (b := b) hd (by dsimp [b]; linarith) a c).mul_left b⁻¹
  have hnorm (n : ℕ) : (∫ τ in Ioi 0, ‖F n τ‖) = ∫ τ in Ioi 0, F n τ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro τ hτ
    have hp : 0 < τ := hτ
    change ‖F n τ‖ = F n τ
    rw [Real.norm_eq_abs,abs_of_nonneg]
    dsimp [F]
    positivity
  have hswap := integral_tsum_of_summable_integral_norm hi
    (by simpa only [hnorm,he] using hs)
  simp_rw [he] at hswap
  rw [tsum_mul_left] at hswap
  refine hswap.trans (setIntegral_congr_fun measurableSet_Ioi (fun τ _ => ?_))
  rw [latticeHeatKernel,← mul_assoc,← Real.exp_add,tsum_mul_left.symm]
  apply tsum_congr
  intro n
  change ((freeCount n a c : ℝ)/n.factorial)*(τ^n*exp (-(b*τ))) = _
  rw [show -(b*τ) = -m*τ + -(2*(d:ℝ))*τ by dsimp [b]; ring]
  ring

private def tiltedSymbol (j : Fin d) (t : ℝ) (θ : UnitAddTorus (Fin d)) : ℂ :=
  ∑ s : Direction d, (exp (t*axisIncrement j s) : ℂ) * mFourier (step 0 s) θ

private theorem tilted_count (j : Fin d) (t : ℝ) (n : ℕ) (z : Grid d) :
    (∫ θ, mFourier (-z) θ * tiltedSymbol j t θ ^ n ∂walkAngleLaw d) =
      (exp (t*(z j : ℝ)) : ℂ) * (freeCount n 0 z : ℂ) := by
  classical
  have hh (k : ℕ) (θ : UnitAddTorus (Fin d)) : tiltedSymbol j t θ^k =
      ∑ w : Word d k, (exp (t*(endpoint k w 0 j : ℝ)) : ℂ)*mFourier (endpoint k w 0) θ := by
    induction k with
    | zero => simp [Word,wordFintype,endpoint,mFourier_zero]
    | succ k ih =>
      rw [pow_succ',ih]
      change _ = ∑ w : Direction d × Word d k, (exp (t*(endpoint k w.2 (step 0 w.1) j : ℝ)) : ℂ)*
        mFourier (endpoint k w.2 (step 0 w.1)) θ
      rw [Fintype.sum_prod_type,tiltedSymbol,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [endpoint_translation k w (step 0 s),mFourier_add]
      simp only [Pi.add_apply,Int.cast_add,step_coordinate,Pi.zero_apply,Int.cast_zero,zero_add,
        mul_add,exp_add,Complex.ofReal_mul]
      ring
  simp_rw [hh,Finset.mul_sum,← mul_assoc,mul_comm (mFourier (-z) _),mul_assoc,← mFourier_add]
  rw [integral_finset_sum _ (fun w _ => ((mFourier _).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _)]
  simp_rw [integral_const_mul,character_integral]
  simp only [freeCount,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases he : endpoint n w 0 = z
  · simp [he]
  · have hn : -z + endpoint n w 0 ≠ 0 := fun h =>
      he (eq_of_sub_eq_zero (by rw [sub_eq_add_neg,add_comm]; exact h))
    simp [hn,he]

private theorem tilted_re (j : Fin d) (t : ℝ) (θ : UnitAddTorus (Fin d)) :
    (tiltedSymbol j t θ).re ≤ (adjacencySymbol θ).re + 2*(cosh t-1) := by
  have hh (i : Fin d) : (∑ b : Bool, ((exp (t*axisIncrement j (i,b)) : ℂ) *
      mFourier (step (0:Grid d) (i,b)) θ).re) =
      2*(fourier 1 (θ i)).re + (if i = j then 2*(cosh t-1)*(fourier 1 (θ i)).re else 0) := by
    have hpos : step (0:Grid d) (i,true) = Pi.single i 1 := by
      funext k; by_cases hk : k=i
      · subst k; simp [step]
      · simp [step,hk]
    have hneg : step (0:Grid d) (i,false) = -(Pi.single i (1:ℤ)) := by
      funext k; by_cases hk : k=i
      · subst k; simp [step]
      · simp [step,hk]
    rw [Fintype.sum_bool,hpos,hneg,mFourier_neg,mFourier_single]
    simp only [Complex.re_ofReal_mul,Complex.conj_re]
    by_cases hi : i=j <;> simp [axisIncrement,hi,cosh_eq] <;> ring
  rw [tiltedSymbol,Complex.re_sum,Fintype.sum_prod_type]
  simp_rw [hh]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,symbol_re]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,add_le_add_iff_left]
  exact mul_le_of_le_one_right (by linarith [one_le_cosh t])
    ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _) |> le_trans (le_abs_self _) )

private theorem tilted_heat_fourier (j : Fin d) (t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (z : Grid d) :
    ((exp (t*(z j : ℝ)) * latticeHeatKernel τ 0 z : ℝ) : ℂ) =
      (exp (-(2*(d:ℝ))*τ) : ℂ) * ∫ θ,
        mFourier (-z) θ * Complex.exp ((τ:ℂ)*tiltedSymbol j t θ) ∂walkAngleLaw d := by
  let F (n : ℕ) (θ : UnitAddTorus (Fin d)) :=
    mFourier (-z) θ * (((τ:ℂ)*tiltedSymbol j t θ)^n/n.factorial)
  have hc : Continuous (tiltedSymbol j t) :=
    continuous_finset_sum _ (fun s _ => continuous_const.mul (mFourier _).continuous)
  let b := τ * axisTilt d t
  have hS (θ : UnitAddTorus (Fin d)) : ‖tiltedSymbol j t θ‖ ≤ axisTilt d t := by
    rw [← axisTilt_sum j]
    apply (norm_sum_le _ _).trans_eq
    simp only [norm_mul,norm_character,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_one]
  have hbound (n : ℕ) (θ : UnitAddTorus (Fin d)) : ‖F n θ‖ ≤ b^n/n.factorial := by
    simp only [F,norm_mul,norm_character,one_mul,norm_div,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hτ,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hS θ) hτ) _) (by positivity)
  have hs := hasSum_integral_of_dominated_convergence (μ := walkAngleLaw d)
    (F := F) (f := fun θ => mFourier (-z) θ * Complex.exp ((τ:ℂ)*tiltedSymbol j t θ))
    (fun n _ => b^n/n.factorial)
    (fun n => (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall (fun _ => (exp_series b).summable)) (integrable_const _)
    (Filter.Eventually.of_forall (fun θ => by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp ℂ ((τ:ℂ)*tiltedSymbol j t θ)).mul_left _))
  have hi (n : ℕ) : (∫ θ, F n θ ∂walkAngleLaw d) =
      (exp (t*(z j : ℝ)) : ℂ) * (((τ^n/n.factorial)*(freeCount n 0 z:ℝ) : ℝ) : ℂ) := by
    have he (θ) : F n θ = ((τ:ℂ)^n/n.factorial)*(mFourier (-z) θ * tiltedSymbol j t θ^n) := by
      simp only [F,mul_pow]; ring
    simp only [he,integral_const_mul,tilted_count]
    push_cast
    ring
  simp_rw [hi] at hs
  rw [← hs.tsum_eq,tsum_mul_left,latticeHeatKernel,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_tsum]
  ring

/-- The same weighted Fourier integral supplies the spatial tail and
the full dimension-dependent smoothing factor simultaneously. -/
theorem latticeHeatKernel_tilt_decay (j : Fin d) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (z : Grid d) :
    latticeHeatKernel τ 0 z ≤ (√(π/(16*τ)))^d * exp (-t*(z j : ℝ) + 2*τ*(cosh t-1)) := by
  have hn : 0 ≤ latticeHeatKernel τ 0 z := by unfold latticeHeatKernel; positivity
  have hh := congrArg norm (tilted_heat_fourier j t hτ.le z)
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,norm_mul,abs_of_pos (exp_pos _)] at hh
  have hb : exp (t*(z j : ℝ))*latticeHeatKernel τ 0 z ≤
      exp (2*τ*(cosh t-1))*(√(π/(16*τ)))^d := by
    rw [hh]
    let V := walkAngleLaw d
    calc
      _ ≤ exp (-(2*(d:ℝ))*τ)* ∫ θ, ‖mFourier (-z) θ * Complex.exp ((τ:ℂ)*tiltedSymbol j t θ)‖ ∂V :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (exp_pos _).le
      _ ≤ exp (2*τ*(cosh t-1)) * ∫ θ, ∏ i, heatAngle (2*τ) (θ i) ∂V := by
        rw [← integral_const_mul,← integral_const_mul]
        have hc : Continuous (fun θ : UnitAddTorus (Fin d) => exp (2*τ*(cosh t-1)) *
            ∏ i, heatAngle (2*τ) (θ i)) := by
          unfold heatAngle; fun_prop
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
          (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        filter_upwards with θ
        simp only [norm_mul,norm_character,one_mul,Complex.norm_exp,Complex.re_ofReal_mul,heatAngle,
          ← Real.exp_sum,← exp_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
        apply exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left (tilted_re j t θ) hτ.le
        rw [symbol_re] at h
        linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        change (∫ θ, ∏ i, heatAngle (2*τ) (θ i) ∂walkAngleLaw d) ≤ _
        rw [walkAngleLaw,integral_fintype_prod_eq_pow,Fintype.card_fin]
        apply pow_le_pow_left₀ (integral_nonneg (fun θ => (exp_pos _).le))
        simpa only [show 8*(2*τ) = 16*τ by ring] using heatAngle_integral (by positivity : 0 < 2*τ)
  rw [neg_mul,exp_add,exp_neg]
  calc
    _ ≤ (exp (2*τ*(cosh t-1))*(√(π/(16*τ)))^d) / exp (t*(z j : ℝ)) :=
      (le_div_iff₀' (exp_pos _)).mpr hb
    _ = _ := by ring

private theorem joint_gaussian {τ : ℝ} (hτ : 0 < τ) (z : Grid d) (j : Fin d)
    (hr : |(z j : ℝ)| ≤ 2*τ) :
    latticeHeatKernel τ 0 z ≤ (√(π/(16*τ)))^d * exp (-|(z j : ℝ)|^2/(8*τ)) := by
  let r := |(z j : ℝ)|
  let t := r/(4*τ)
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) (by positivity)
  have ht' : t ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 4*τ)).mpr (by linarith)
  have hs : latticeHeatKernel τ 0 z ≤ (√(π/(16*τ)))^d * exp (-t*r + 2*τ*(cosh t-1)) := by
    by_cases hz : 0 ≤ (z j : ℝ)
    · simpa only [r,abs_of_nonneg hz] using latticeHeatKernel_tilt_decay j t hτ z
    · simpa only [r,abs_of_neg (lt_of_not_ge hz),neg_neg,cosh_neg,neg_mul_neg] using
        latticeHeatKernel_tilt_decay j (-t) hτ z
  have hc := cosh_half_mass (by positivity : 0 ≤ 2*t) (by linarith)
  rw [show 2*t/2=t by ring] at hc
  apply hs.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity))
  calc
    _ ≤ -t*r+τ*((2*t)^2/2) := by nlinarith [mul_le_mul_of_nonneg_left hc hτ.le]
    _ = _ := by dsimp [t,r]; field_simp; ring

theorem inverse_gaussian_integral {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    (∫ τ : ℝ in Ioi 0, τ^(-p) * exp (-R/τ)) = (1/R)^(p-1) * Gamma (p-1) := by
  rw [← integral_comp_rpow_Ioi _ (by norm_num : (-1:ℝ) ≠ 0),
    ← integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hp) hR]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  simp only [abs_neg,abs_one,one_mul,smul_eq_mul,Real.rpow_neg_one,div_inv_eq_mul]
  rw [Real.inv_rpow hx'.le, ← Real.rpow_neg hx'.le,neg_neg,← mul_assoc,
    ← Real.rpow_add hx',show (-1:ℝ)-1+p = p-1-1 by ring,neg_mul]

private theorem long_heat_mass {μ τ : ℝ} (hτ : 0 < τ) (z : Grid d) (j : Fin d)
    (hr : |(z j : ℝ)| ≤ 2*τ) :
    exp (-μ^2*τ)*latticeHeatKernel τ 0 z ≤
      exp (-μ*|(z j : ℝ)|/4)*(√(π/16))^d * (τ^(-(d:ℝ)/2)*exp (-(|(z j : ℝ)|^2/16)/τ)) := by
  let r := |(z j : ℝ)|
  have hs := mul_le_mul_of_nonneg_left (joint_gaussian hτ z j hr) (exp_pos (-μ^2*τ)).le
  have hsq : -μ^2*τ-r^2/(8*τ) ≤ -μ*r/4-r^2/(16*τ) := by
    field_simp [hτ]
    nlinarith [sq_nonneg (4*μ*τ-r/2),sq_nonneg r]
  have hpow : (√(π/(16*τ)))^d = (√(π/16))^d * τ^(-(d:ℝ)/2) := by
    rw [show π/(16*τ) = (π/16)/τ by ring,Real.sqrt_div (by positivity),div_pow,
      div_eq_mul_inv,Real.sqrt_eq_rpow τ,← Real.rpow_mul_natCast hτ.le]
    rw [show -(d:ℝ)/2 = -((1/2:ℝ)*d) by ring,Real.rpow_neg hτ.le]
  apply hs.trans
  rw [hpow]
  calc
    _ = ((√(π/16))^d * τ^(-(d:ℝ)/2)) * exp (-μ^2*τ-r^2/(8*τ)) := by
      rw [sub_eq_add_neg,exp_add]; dsimp [r]; ring_nf
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsq)
        (show 0 ≤ (√(π/16))^d * τ^(-(d:ℝ)/2) by positivity)
      refine hh.trans_eq ?_
      rw [sub_eq_add_neg,exp_add]
      dsimp [r]
      ring_nf

/-- Off the pole the integrated heat estimate splits into an exponentially
small short-time term and the Newtonian massive tail. -/
theorem latticeMassiveGreen_spatial (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (z : Grid d)
    (j : Fin d) (hz : z j ≠ 0) :
    let r := |(z j : ℝ)|
    latticeMassiveGreen (μ^2) 0 z ≤ r/2*exp (-r/4) +
      exp (-μ*r/4)*(√(π/16))^d * ((16/r^2)^((d:ℝ)/2-1)*Gamma ((d:ℝ)/2-1)) := by
  let r := |(z j : ℝ)|
  let p := (d:ℝ)/2
  let R := r^2/16
  have hr : 0 < r := abs_pos.mpr (by exact_mod_cast hz)
  have hp : 1 < p := by
    have hh : (2:ℝ) < d := by exact_mod_cast hd
    dsimp [p]
    linarith
  have hR : 0 < R := by dsimp [R]; positivity
  let f (τ : ℝ) := τ^(-p)*exp (-R/τ)
  let S := Ioc (0:ℝ) (r/2)
  let small := S.indicator (fun _ => exp (-r/4))
  let C := exp (-μ*r/4)*(√(π/16))^d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hf : IntegrableOn f (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    change (∫ τ in Ioi 0, τ^(-p)*exp (-R/τ)) ≠ 0
    rw [inverse_gaussian_integral hp hR]
    exact (mul_pos (rpow_pos_of_pos (by positivity) _) (Gamma_pos_of_pos (sub_pos.mpr hp))).ne'
  have hsmall : IntegrableOn small (Ioi 0) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hpos (τ : ℝ) (hτ : 0 < τ) : 0 ≤ f τ := by dsimp [f]; positivity
  have h : latticeMassiveGreen (μ^2) 0 z ≤ ∫ τ in Ioi 0, small τ + C*f τ := by
    rw [latticeMassiveGreen_laplace (by omega) (sq_pos_of_pos hμ)]
    refine integral_mono_of_nonneg ?_ (hsmall.add (hf.const_mul C)) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ ht
      have hτ : 0 < τ := ht
      change 0 ≤ exp (-μ^2*τ)*latticeHeatKernel τ 0 z
      unfold latticeHeatKernel
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ ht
      have hτ : 0 < τ := ht
      by_cases hshort : τ ≤ r/2
      · have hs : τ ∈ S := ⟨hτ,hshort⟩
        rw [show small τ = exp (-r/4) from indicator_of_mem hs _]
        have hmin : r/4 ≤ r^2/(8*τ) := (le_div_iff₀ (by positivity)).mpr
          (by nlinarith [mul_le_mul_of_nonneg_left hshort hr.le])
        have hheat := latticeHeatKernel_gaussian hτ (0:Grid d) z j
        simp only [Pi.zero_apply,Int.cast_zero,sub_zero] at hheat
        change latticeHeatKernel τ 0 z ≤ exp (-min (r^2/(8*τ)) (r/4)) at hheat
        rw [min_eq_right hmin,← neg_div] at hheat
        calc
          _ ≤ exp (-μ^2*τ)*exp (-r/4) := mul_le_mul_of_nonneg_left hheat (exp_pos _).le
          _ ≤ exp (-r/4) := mul_le_of_le_one_left (exp_pos _).le
            (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg μ)) hτ.le))
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hC (hpos τ hτ))
      · have hs : τ ∉ S := fun h => hshort h.2
        rw [show small τ = 0 from indicator_of_notMem hs _,zero_add]
        have hg := long_heat_mass (μ := μ) hτ z j (show r ≤ 2*τ by linarith [lt_of_not_ge hshort])
        simpa only [C,f,R,r,p,neg_div] using hg
  have hSI : (∫ τ in Ioi 0, small τ) = r/2 * exp (-r/4) := by
    rw [show (∫ τ in Ioi 0, small τ) = ∫ τ in Ioi 0 ∩ S, exp (-r/4) from setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (show S ⊆ Ioi 0 from fun _ hx => hx.1),setIntegral_const,
      Real.volume_real_Ioc_of_le (by positivity : 0 ≤ r/2),sub_zero,smul_eq_mul]
  rw [integral_add hsmall (hf.const_mul C),hSI,integral_const_mul] at h
  change _ ≤ r/2 * exp (-r/4) + C * (∫ τ in Ioi 0, τ^(-p)*exp (-R/τ)) at h
  rw [inverse_gaussian_integral hp hR,show 1/R = 16/r^2 by dsimp [R]; ring] at h
  exact h

private theorem latticeGreen_uniform (hd : 2 < d) {μ : ℝ} (hμ : 0 < μ) (z : Grid d) :
    latticeMassiveGreen (μ^2) 0 z ≤ 1 + (√(π/16))^d *
      (∫ τ : ℝ in Ioi 1, τ^(-(d:ℝ)/2)) := by
  let f (τ : ℝ) := τ^(-(d:ℝ)/2)
  let C := (√(π/16))^d
  let S := Ioc (0:ℝ) 1
  let T := Ioi (1:ℝ)
  let u := S.indicator (fun _ => (1:ℝ))
  let v := T.indicator f
  have hu : IntegrableOn u (Ioi 0) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hv : IntegrableOn v (Ioi 0) := by
    apply Integrable.integrableOn
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    apply integrableOn_Ioi_rpow_of_lt _ zero_lt_one
    have hh : (2:ℝ) < d := by exact_mod_cast hd
    linarith
  have h : latticeMassiveGreen (μ^2) 0 z ≤ ∫ τ in Ioi 0, u τ+C*v τ := by
    rw [latticeMassiveGreen_laplace (by omega) (sq_pos_of_pos hμ)]
    refine integral_mono_of_nonneg ?_ (hu.add (hv.const_mul C)) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ ht
      have hτ : 0 < τ := ht
      change 0 ≤ exp (-μ^2*τ)*latticeHeatKernel τ 0 z
      unfold latticeHeatKernel
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ ht
      have hτ : 0 < τ := ht
      have hK : 0 ≤ latticeHeatKernel τ 0 z := by unfold latticeHeatKernel; positivity
      apply (mul_le_of_le_one_left hK (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg μ)) hτ.le))).trans
      by_cases h : τ ≤ 1
      · have hS : τ ∈ S := ⟨hτ,h⟩
        have hT : τ ∉ T := not_lt.mpr h
        simp only [u,v,indicator_of_mem hS,indicator_of_notMem hT,mul_zero,add_zero]
        simpa using latticeHeatKernel_tilt hτ.le (0:Grid d) z (⟨0,by omega⟩ : Fin d) 0
      · have hS : τ ∉ S := fun h' => h h'.2
        have hT : τ ∈ T := lt_of_not_ge h
        simp only [u,v,indicator_of_notMem hS,indicator_of_mem hT,zero_add]
        apply (latticeHeatKernel_time_decay hτ z).trans_eq
        rw [show π/(16*τ) = (π/16)/τ by ring,Real.sqrt_div (by positivity),div_pow,div_eq_mul_inv,
          Real.sqrt_eq_rpow τ,← Real.rpow_mul_natCast hτ.le]
        simp only [C,f,show -(d:ℝ)/2 = -((1/2:ℝ)*d) by ring,Real.rpow_neg hτ.le]
  have hu' : (∫ τ in Ioi 0, u τ) = 1 := by
    rw [show (∫ τ in Ioi 0, u τ) = ∫ τ in Ioi 0 ∩ S, (1:ℝ) from setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (show S ⊆ Ioi 0 from fun _ hx => hx.1),setIntegral_const,
      Real.volume_real_Ioc_of_le zero_le_one]
    norm_num
  have hv' : (∫ τ in Ioi 0, v τ) = ∫ τ in T, f τ := by
    rw [show (∫ τ in Ioi 0, v τ) = ∫ τ in Ioi 0 ∩ T, f τ from setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (show T ⊆ Ioi 0 from fun _ hx => (show (0:ℝ)<_ from zero_lt_one.trans (mem_Ioi.mp hx)))]
  rwa [integral_add hu (hv.const_mul C),hu',integral_const_mul,hv'] at h

/-- The zeroth-difference estimate in (M.7) for the actual full-lattice
Green function, with a mass-independent constant and `κ = 1/8`. -/
theorem latticeMassiveGreen_M7 (d : ℕ) (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ z : Grid d,
      let r := ‖fun i => (z i : ℝ)‖
      latticeMassiveGreen (μ^2) 0 z ≤ C*(1+r)^(2-(d:ℝ)) * exp (-μ*r/8) := by
  let A : ℝ := 8^d * d.factorial
  let q := (d:ℝ)/2-1
  let B := (√(π/16))^d * (16^q * Gamma q)
  let U : ℝ := 1 + (√(π/16))^d * (∫ τ : ℝ in Ioi 1, τ^(-(d:ℝ)/2))
  have hd' : (2:ℝ)<d := by exact_mod_cast hd
  have hq : 0 < q := by dsimp [q]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : 0 ≤ U := by
    have hh : 0 ≤ ∫ τ : ℝ in Ioi 1, τ^(-(d:ℝ)/2) := integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ; exact Real.rpow_nonneg (zero_lt_one.trans hτ).le _)
    dsimp [U]
    positivity
  refine ⟨max U ((A+B)*(2:ℝ)^((d:ℝ)-2)),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro μ hμ h₁ z
  let r := ‖fun i => (z i : ℝ)‖
  change _ ≤ _*(1+r)^_ * exp (-μ*r/8)
  by_cases hz : z = 0
  · subst z
    have hr₀ : r = 0 := by
      change ‖fun i => (((0 : Grid d) i : ℤ) : ℝ)‖ = 0
      rw [show (fun i => (((0 : Grid d) i : ℤ) : ℝ)) = (0 : Fin d → ℝ) by funext; simp,norm_zero]
    rw [hr₀]
    simpa only [add_zero,one_rpow,mul_one,mul_zero,zero_div,exp_zero] using
      (latticeGreen_uniform hd hμ (0:Grid d)).trans (le_max_left U ((A+B)*(2:ℝ)^((d:ℝ)-2)))
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |(z i : ℝ)|)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have hrj : r = |(z j : ℝ)| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun i => hj i (Finset.mem_univ _)))
    (norm_le_pi_norm (fun i => (z i : ℝ)) j)
  have hj0 : z j ≠ 0 := by
    intro hj0
    apply hz
    funext i
    have hh := hj i (Finset.mem_univ _)
    simp [hj0] at hh
    exact_mod_cast hh
  have hr : 1 ≤ r := by
    rw [hrj,← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |z j| from (Int.add_one_le_iff.mpr (abs_pos.mpr hj0)))
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hs := latticeMassiveGreen_spatial hd hμ z j hj0
  change _ ≤ _ at hs
  rw [← hrj] at hs
  let e := 2-(d:ℝ)
  have hshort : r/2*exp (-r/4) ≤ A*r^e * exp (-μ*r/8) := by
    have ht := Real.pow_div_factorial_le_exp (r/8) (by positivity) d
    have hp : r^(d-2) * (r/2) ≤ r^d := by
      calc
        _ ≤ r^(d-2)*r := by gcongr; linarith
        _ = r^(d-2+1) := (pow_succ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hr (by omega)
    have hA' : r^d ≤ A*exp (r/8) := by
      rw [div_pow] at ht
      dsimp [A]
      field_simp at ht
      linarith
    have he : r^e = (r^(d-2))⁻¹ := by
      rw [show e = -((d-2:ℕ):ℝ) by dsimp [e]; rw [Nat.cast_sub (by omega)]; norm_num,
        Real.rpow_neg hr'.le,Real.rpow_natCast]
    have hh : r/2 ≤ (A*r^e)*exp (r/8) := by
      rw [he]
      rw [show (A*(r^(d-2))⁻¹)*exp (r/8) = A*exp (r/8)/r^(d-2) by ring]
      exact (le_div_iff₀' (pow_pos hr' (d-2))).mpr (hp.trans hA')
    calc
      _ ≤ ((A*r^e)*exp (r/8))*exp (-r/4) := mul_le_mul_of_nonneg_right hh (exp_pos _).le
      _ = (A*r^e)*exp (-r/8) := by rw [mul_assoc,← exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h₁ hr'.le])) (by positivity)
  have hlong : exp (-μ*r/4)*(√(π/16))^d *((16/r^2)^q*Gamma q) ≤ B*r^e * exp (-μ*r/8) := by
    have he : (16/r^2)^q = (16:ℝ)^q * r^e := by
      rw [Real.div_rpow (by norm_num) (sq_nonneg r),← Real.rpow_natCast_mul hr'.le,div_eq_mul_inv,
        ← Real.rpow_neg hr'.le]
      congr 2
      dsimp [e,q]
      ring
    rw [he]
    calc
      _ = B*r^e*exp (-μ*r/4) := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_pos hμ hr'])) (by positivity)
  have hc : r^e ≤ (2:ℝ)^((d:ℝ)-2)*(1+r)^e := by
    have hh := Real.rpow_le_rpow_of_nonpos (show 0 < 1+r by positivity)
      (show 1+r ≤ 2*r by linarith) (show e ≤ 0 by dsimp [e]; linarith)
    rw [Real.mul_rpow (by norm_num) hr'.le] at hh
    have hpos : 0 < (2:ℝ)^e := by positivity
    have he : (2:ℝ)^((d:ℝ)-2) = ((2:ℝ)^e)⁻¹ := by
      rw [show (d:ℝ)-2 = -e by dsimp [e]; ring,Real.rpow_neg (by norm_num)]
    rw [he,← div_eq_inv_mul]
    exact (le_div_iff₀' hpos).mpr hh
  calc
    _ ≤ (A*r^e+B*r^e)*exp (-μ*r/8) := hs.trans (by rw [add_mul]; exact add_le_add hshort hlong)
    _ ≤ ((A+B)*(2:ℝ)^((d:ℝ)-2))*(1+r)^e * exp (-μ*r/8) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [← add_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (exp_pos _).le

/-- Translation invariance makes the estimate apply with an arbitrary
source. Killing at exit then gives the same upper bound in every pinned box. -/
theorem pinnedMassive_M7 (d : ℕ) (hd : 2 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ x y : Site d N,
      let r := ‖fun i => ((gridSite y i : ℝ) - gridSite x i)‖
      (pinnedMassive d N (2*d+μ^2))⁻¹ x y ≤ C*(1+r)^(2-(d:ℝ))*exp (-μ*r/8) := by
  obtain ⟨C,hC,h⟩ := latticeMassiveGreen_M7 d hd
  refine ⟨C,hC,?_⟩
  intro N μ hμ h₁ x y
  let a := gridSite x
  let c := gridSite y
  have htr (n) : freeProbability n a c = freeProbability n 0 (c-a) := by
    have hh := freeCount_add n a c (-a)
    simpa only [freeProbability,← sub_eq_add_neg,sub_self,hh] using
      congrArg (fun k : ℕ => (k:ℝ)/(2*(d:ℝ))^n) hh.symm
  have hG : latticeMassiveGreen (μ^2) a c = latticeMassiveGreen (μ^2) 0 (c-a) := by
    simp only [latticeMassiveGreen,htr]
  have hk := (pinnedMassive_le_latticeMassiveGreen (by omega) (sq_pos_of_pos hμ) x y).trans
    (hG.le.trans (h hμ h₁ (c-a)))
  simpa only [Pi.sub_apply,Int.cast_sub,a,c] using hk

/-- Successive forward spatial differences by arbitrary integer steps.
Using negative steps gives backward differences in the same formula. -/
def latticeHeatDiff (τ : ℝ) : List (Grid d) → Grid d → ℝ
  | [], z => latticeHeatKernel τ 0 z
  | h :: hs, z => latticeHeatDiff τ hs (z+h) - latticeHeatDiff τ hs z

private def shiftMultiplier (j : Fin d) (t : ℝ) (h : Grid d) (θ : UnitAddTorus (Fin d)) : ℂ :=
  (exp (-t*(h j : ℝ)) : ℂ) * mFourier (-h) θ - 1

private def differenceMultiplier (j : Fin d) (t : ℝ) (hs : List (Grid d)) (θ : UnitAddTorus (Fin d)) :=
  (hs.map (fun h => shiftMultiplier j t h θ)).prod

private theorem continuous_diffMultiplier (j : Fin d) (t : ℝ) (hs : List (Grid d)) :
    Continuous (differenceMultiplier j t hs) := by
  induction hs with
  | nil => exact continuous_const
  | cons h hs ih => exact ((continuous_const.mul (mFourier _).continuous).sub continuous_const).mul ih

/-- Exact tilted Fourier formula for the first, second and all iterated
differences of the actual heat kernel at a prescribed target. -/
theorem latticeHeatDiff_fourier (j : Fin d) (t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hs : List (Grid d))
    (z : Grid d) :
    ((exp (t*(z j : ℝ))*latticeHeatDiff τ hs z : ℝ) : ℂ) =
      (exp (-(2*(d:ℝ))*τ) : ℂ)* ∫ θ, mFourier (-z) θ *
        (hs.map (fun h => (exp (-t*(h j : ℝ)) : ℂ)*mFourier (-h) θ-1)).prod *
        Complex.exp ((τ:ℂ)*(∑ s : Direction d,
          (exp (t*axisIncrement j s) : ℂ)*mFourier (step 0 s) θ)) ∂walkAngleLaw d := by
  let W (θ : UnitAddTorus (Fin d)) := Complex.exp ((τ:ℂ)*tiltedSymbol j t θ)
  have hS : Continuous (tiltedSymbol j t) :=
    continuous_finset_sum _ (fun s _ => continuous_const.mul (mFourier _).continuous)
  have hw : Continuous W := Complex.continuous_exp.comp (continuous_const.mul hS)
  change _ = _ * ∫ θ, mFourier (-z) θ * differenceMultiplier j t hs θ * W θ ∂walkAngleLaw d
  induction hs generalizing z with
  | nil => simpa only [differenceMultiplier,List.map_nil,List.prod_nil,mul_one,latticeHeatDiff,W]
      using tilted_heat_fourier j t hτ z
  | cons h hs ih =>
    let D := differenceMultiplier j t hs
    have hi (a : Grid d) : Integrable (fun θ => mFourier (-a) θ * D θ * W θ) (walkAngleLaw d) :=
      (((mFourier _).continuous.mul (continuous_diffMultiplier j t hs)).mul hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let E : ℂ := exp (-t*(h j : ℝ))
    have he : (exp (t*(z j : ℝ)) : ℂ) = E * (exp (t*((z+h) j : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_mul,← exp_add,Pi.add_apply,Int.cast_add]
      exact congrArg (fun v : ℝ => (exp v : ℂ)) (by ring)
    have hp (θ : UnitAddTorus (Fin d)) : mFourier (-z) θ * differenceMultiplier j t (h::hs) θ * W θ =
        E*(mFourier (-(z+h)) θ * D θ * W θ) - mFourier (-z) θ*D θ*W θ := by
      change mFourier (-z) θ * ((E*mFourier (-h) θ-1)*D θ)*W θ = _
      rw [neg_add,mFourier_add]
      ring
    simp only [latticeHeatDiff,Complex.ofReal_mul,Complex.ofReal_sub,mul_sub,hp]
    nth_rw 1 [he]
    rw [mul_assoc,← Complex.ofReal_mul,ih (z+h),← Complex.ofReal_mul,ih z,
      integral_sub ((hi (z+h)).const_mul E) (hi z),integral_const_mul]
    ring

theorem heatDiff_integrable {m : ℝ} (hm : 0 < m) (hd : 0 < d) (hs : List (Grid d)) (z : Grid d) :
    IntegrableOn (fun τ => exp (-m*τ)*latticeHeatDiff τ hs z) (Ioi 0) := by
  induction hs generalizing z with
  | nil =>
    have hmeas : Measurable (fun τ => exp (-m*τ)*latticeHeatKernel τ 0 z) := by
      unfold latticeHeatKernel
      apply Measurable.mul (by fun_prop)
      apply Measurable.mul (by fun_prop)
      let f (n : ℕ) (τ : ℝ) := (τ^n/n.factorial)*(freeCount n 0 z : ℝ)
      apply measurable_of_tendsto_metrizable'
        (f := fun n τ => ∑ k ∈ Finset.range n, f k τ) Filter.atTop
        (fun n => by dsimp [f]; fun_prop)
      apply tendsto_pi_nhds.mpr
      intro τ
      apply Summable.tendsto_sum_tsum_nat
      apply ((exp_series (|τ| * (2*d))).summable.of_norm_bounded)
      intro n
      have hc := (div_le_one (by positivity : 0 < (2*(d:ℝ))^n)).mp (freeProbability_le_one hd n 0 z)
      simp only [f,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),mul_pow]
      calc
        _ ≤ (|τ|^n / n.factorial)*(2*(d:ℝ))^n := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = |τ|^n*(2^n*(d:ℝ)^n)/n.factorial := by rw [mul_pow]; ring
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have ht : 0 < τ := hτ
    have hpos : 0 ≤ latticeHeatKernel τ 0 z := by unfold latticeHeatKernel; positivity
    have hle := latticeHeatKernel_tilt ht.le (0:Grid d) z (⟨0,hd⟩ : Fin d) 0
    simp only [neg_zero,zero_mul,cosh_zero,sub_self,mul_zero,add_zero,exp_zero] at hle
    simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le hpos)]
    exact mul_le_of_le_one_right (exp_pos _).le hle
  | cons h hs ih =>
    simpa only [latticeHeatDiff,mul_sub] using (ih (z+h)).sub (ih z)

/-- Corresponding spatial differences of the infinite-lattice resolvent. -/
def latticeGreenDiff (m : ℝ) : List (Grid d) → Grid d → ℝ
  | [], z => latticeMassiveGreen m 0 z
  | h :: hs, z => latticeGreenDiff m hs (z+h) - latticeGreenDiff m hs z

/-- Differencing commutes with the massive Laplace transform since each
shifted heat kernel is integrable against the positive-mass weight. -/
theorem latticeGreenDiff_laplace {m : ℝ} (hm : 0 < m) (hd : 0 < d) (hs : List (Grid d)) (z : Grid d) :
    latticeGreenDiff m hs z = ∫ τ in Ioi 0, exp (-m*τ)*latticeHeatDiff τ hs z := by
  induction hs generalizing z with
  | nil => exact latticeMassiveGreen_laplace hd hm 0 z
  | cons h hs ih =>
    simp only [latticeGreenDiff,latticeHeatDiff,mul_sub,ih,
      integral_sub (heatDiff_integrable hm hd hs (z+h)) (heatDiff_integrable hm hd hs z)]

private theorem heatDiff_bound_of_multiplier (j : Fin d) (t : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hs : List (Grid d)) (z : Grid d) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ θ, ‖differenceMultiplier j t hs θ‖ * ∏ i, heatAngle τ (θ i) ≤ K) :
    |latticeHeatDiff τ hs z| ≤ K*(√(π/(8*τ)))^d * exp (-t*(z j : ℝ)+2*τ*(cosh t-1)) := by
  let D := differenceMultiplier j t hs
  let W (θ : UnitAddTorus (Fin d)) := Complex.exp ((τ:ℂ)*tiltedSymbol j t θ)
  have hh := congrArg norm (latticeHeatDiff_fourier j t hτ.le hs z)
  change ‖((exp (t*(z j : ℝ))*latticeHeatDiff τ hs z : ℝ) : ℂ)‖ =
    ‖(exp (-(2*(d:ℝ))*τ):ℂ)* ∫ θ, mFourier (-z) θ * D θ * W θ ∂walkAngleLaw d‖ at hh
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),norm_mul] at hh
  have hpt (θ : UnitAddTorus (Fin d)) :
      exp (-(2*(d:ℝ))*τ) * ‖mFourier (-z) θ * D θ * W θ‖ ≤
        (exp (2*τ*(cosh t-1))*K) * ∏ i, heatAngle τ (θ i) := by
    let H := ∏ i, heatAngle τ (θ i)
    have hbase : exp (-(2*(d:ℝ))*τ) * ‖W θ‖ ≤ exp (2*τ*(cosh t-1))*(H*H) := by
      simp only [W,Complex.norm_exp,Complex.re_ofReal_mul,H,heatAngle,← Real.exp_sum,← exp_add,
        mul_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.mul_sum]
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (tilted_re j t θ) hτ.le
      rw [symbol_re] at h
      linarith
    have hpos : 0 ≤ H := Finset.prod_nonneg (fun _ _ => (exp_pos _).le)
    simp only [norm_mul,norm_character,one_mul]
    calc
      _ = ‖D θ‖ * (exp (-(2*(d:ℝ))*τ) * ‖W θ‖) := by ring
      _ ≤ ‖D θ‖ * (exp (2*τ*(cosh t-1))*(H*H)) := mul_le_mul_of_nonneg_left hbase (norm_nonneg _)
      _ = (exp (2*τ*(cosh t-1)) * (‖D θ‖*H))*H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb θ) (exp_pos _).le) hpos
  have hi : exp (t*(z j : ℝ))*|latticeHeatDiff τ hs z| ≤
      (exp (2*τ*(cosh t-1))*K) * (√(π/(8*τ)))^d := by
    rw [hh]
    calc
      _ ≤ exp (-(2*(d:ℝ))*τ)* ∫ θ, ‖mFourier (-z) θ * D θ * W θ‖ ∂walkAngleLaw d :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (exp_pos _).le
      _ ≤ (exp (2*τ*(cosh t-1))*K) * ∫ θ, ∏ i, heatAngle τ (θ i) ∂walkAngleLaw d := by
        rw [← integral_const_mul,← integral_const_mul]
        have hc : Continuous (fun θ : UnitAddTorus (Fin d) => (exp (2*τ*(cosh t-1))*K) *
            ∏ i, heatAngle τ (θ i)) := by unfold heatAngle; fun_prop
        exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
          (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall hpt)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (exp_pos _).le hK)
        rw [walkAngleLaw,integral_fintype_prod_eq_pow,Fintype.card_fin]
        exact pow_le_pow_left₀ (integral_nonneg (fun θ => (exp_pos _).le)) (heatAngle_integral hτ) _
  calc
    _ ≤ _ := (le_div_iff₀' (exp_pos _)).mpr hi
    _ = _ := by rw [exp_add,neg_mul,exp_neg]; ring

/-- Sharp powers of heat time for one or two signed bond differences,
including repeated directions. One half of the symbol supplies spatial decay. -/
theorem latticeHeatDiff_tilt_decay (j : Fin d) {t τ : ℝ} (hτ : 0 < τ) (ht : |t| ≤ 1)
    (ss : List (Direction d)) (hn : ss.length ≤ 2) (z : Grid d) :
    |latticeHeatDiff τ (ss.map (step 0)) z| ≤
      (2*|t| + 1 / √(τ/2))^ss.length * (√(π/(8*τ)))^d *
        exp (-t*(z j : ℝ)+2*τ*(cosh t-1)) := by
  apply heatDiff_bound_of_multiplier j t hτ _ z _ (by positivity)
  intro θ
  let Q := ∑ i, (1-(fourier 1 (θ i)).re)
  have hprod : (∏ i, heatAngle τ (θ i)) = exp (-τ*Q) := by
    simp only [heatAngle,← Real.exp_sum,← Finset.mul_sum,Q]
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr
    ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))))
  have cancel (a b : ℝ) (h : a * exp (-(2*τ)*Q) ≤ b * exp (-τ*Q)) :
      a * exp (-τ*Q) ≤ b := by
    apply (mul_le_mul_iff_left₀ (exp_pos (-τ*Q))).mp
    rwa [mul_assoc,← exp_add, show -τ*Q + -τ*Q = -(2*τ)*Q by ring]
  rw [hprod]
  cases ss with
  | nil =>
    simpa only [differenceMultiplier,List.map_nil,List.prod_nil,norm_one,one_mul,List.length_nil,
      pow_zero] using (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) hQ))
  | cons s ss =>
    cases ss with
    | nil =>
      simp only [differenceMultiplier,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        shiftMultiplier,List.length_cons,List.length_nil,Nat.zero_add,pow_one]
      apply (cancel _ _ (heatMultiplier_axis_first j s θ hτ ht)).trans
      apply add_le_add_left
      exact one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt (by linarith))
    | cons u us =>
      have he : us = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn; omega)
      subst us
      simp only [differenceMultiplier,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        norm_mul,shiftMultiplier,List.length_cons,List.length_nil,Nat.zero_add]
      exact cancel _ _ (heatMultiplier_axis_second j s u θ hτ ht)

/-- The short-time part of the differentiated kernel retains exponential
spatial decay even for the two translations which shorten the distance most. -/
theorem latticeHeatDiff_short (j : Fin d) {τ : ℝ} (hτ : 0 < τ) (ss : List (Direction d))
    (hn : ss.length ≤ 2) (z : Grid d) (hr : 4 ≤ |(z j : ℝ)|) (ht : τ ≤ |(z j : ℝ)|/2) :
    |latticeHeatDiff τ (ss.map (step 0)) z| ≤ (2:ℝ)^ss.length * exp (-|(z j : ℝ)|/16) := by
  let r := |(z j : ℝ)|
  have aux (ls : List (Direction d)) (a : Grid d) (ha : r/2 + (ls.length:ℝ) ≤ |(a j:ℝ)|) :
      |latticeHeatDiff τ (ls.map (step 0)) a| ≤ (2:ℝ)^ls.length*exp (-r/16) := by
    induction ls generalizing a with
    | nil =>
      simp only [List.map_nil,latticeHeatDiff,List.length_nil,pow_zero,one_mul]
      rw [abs_of_nonneg (show 0 ≤ latticeHeatKernel τ 0 a by unfold latticeHeatKernel; positivity)]
      have hh := latticeHeatKernel_gaussian hτ (0:Grid d) a j
      simp only [Pi.zero_apply,Int.cast_zero,sub_zero] at hh
      apply hh.trans (exp_le_exp.mpr _)
      simp only [List.length_nil,Nat.cast_zero,add_zero] at ha
      have h₁ : r/16 ≤ |(a j:ℝ)|^2/(8*τ) := by
        apply (le_div_iff₀ (by positivity : 0 < 8*τ)).mpr
        have hr' : 0 ≤ r := abs_nonneg _
        change τ ≤ r/2 at ht
        nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ r/2) ha,
          mul_le_mul_of_nonneg_right ht hr']
      have h₂ : r/16 ≤ |(a j:ℝ)|/4 := by linarith
      linarith [le_min h₁ h₂]
    | cons s ls ih =>
      have hinc : |(step (0:Grid d) s j : ℝ)| ≤ 1 := by
        rw [step_coordinate]
        cases s with
        | mk i b => cases b <;> by_cases he : i=j <;> simp [axisIncrement,he]
      have hab : |(a j:ℝ)| ≤ |((a+step 0 s) j:ℝ)| + |(step (0:Grid d) s j:ℝ)| := by
        simpa only [Pi.add_apply,Int.cast_add,add_sub_cancel_right] using
          abs_sub ((a j:ℝ)+(step (0:Grid d) s j:ℝ)) (step (0:Grid d) s j:ℝ)
      simp only [List.length_cons,Nat.cast_succ] at ha
      calc
        _ ≤ |latticeHeatDiff τ (ls.map (step 0)) (a+step 0 s)| +
            |latticeHeatDiff τ (ls.map (step 0)) a| := abs_sub _ _
        _ ≤ _ := (add_le_add (ih _ (by linarith)) (ih _ (by linarith))).trans_eq
          (by rw [List.length_cons,pow_succ]; ring)
  apply aux
  have hn' : (ss.length:ℝ) ≤ 2 := by exact_mod_cast hn
  change 4 ≤ r at hr
  linarith

/-- In the diffusive time range, each signed unit difference costs exactly
one inverse square root of time. A remaining Gaussian makes the estimate integrable. -/
theorem latticeHeatDiff_long_mass (j : Fin d) {μ τ : ℝ} (hτ : 0 < τ) (ss : List (Direction d))
    (hn : ss.length ≤ 2) (z : Grid d) (hr : |(z j : ℝ)| ≤ 2*τ) :
    let r := |(z j : ℝ)|
    exp (-μ^2*τ) * |latticeHeatDiff τ (ss.map (step 0)) z| ≤
      (16:ℝ)^ss.length*(√(π/8))^d * exp (-μ*r/8) *
        (τ^(-((d:ℝ)+ss.length)/2) * exp (-(r^2/32)/τ)) := by
  let r := |(z j : ℝ)|
  let t := r/(4*τ)
  let u := √τ
  have hu : 0 < u := sqrt_pos.mpr hτ
  have hut : u^2=τ := sq_sqrt hτ.le
  let x := r/u
  have hx : 0 ≤ x := div_nonneg (abs_nonneg _) hu.le
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) (by positivity)
  have ht' : t ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 4*τ)).mpr (by linarith)
  let F := 2*t+1/√(τ/2)
  let H := (√(π/(8*τ)))^d
  have hheat : |latticeHeatDiff τ (ss.map (step 0)) z| ≤ F^ss.length * H * exp (-r^2/(8*τ)) := by
    have hb : |latticeHeatDiff τ (ss.map (step 0)) z| ≤ F^ss.length * H * exp (-t*r+2*τ*(cosh t-1)) := by
      by_cases hz : 0 ≤ (z j : ℝ)
      · simpa only [F,r,abs_of_nonneg ht,abs_of_nonneg hz] using
          latticeHeatDiff_tilt_decay j hτ (show |t| ≤ 1 by rw [abs_of_nonneg ht]; linarith) ss hn z
      · simpa only [F,r,abs_of_neg (lt_of_not_ge hz),abs_neg,abs_of_nonneg ht,cosh_neg,
          neg_mul_neg,neg_neg] using
          latticeHeatDiff_tilt_decay j hτ (show |-t| ≤ 1 by rw [abs_neg,abs_of_nonneg ht]; linarith) ss hn z
    have hcos := cosh_half_mass (show 0 ≤ 2*t by positivity) (by linarith)
    rw [show 2*t/2=t by ring] at hcos
    apply hb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by dsimp [F,H]; positivity))
    calc
      _ ≤ -t*r + τ*((2*t)^2/2) := by nlinarith [mul_le_mul_of_nonneg_left hcos hτ.le]
      _ = _ := by dsimp [t]; field_simp; ring
  have hx2 : x^2 = r^2/τ := by dsimp [x]; rw [div_pow,hut]
  have hF : F ≤ (16/u)*exp (x^2/64) := by
    have h : u/2 ≤ √(τ/2) := by
      have hh := sq_sqrt (show 0 ≤ τ/2 by positivity)
      nlinarith [sqrt_nonneg (τ/2),hu.le]
    have hv : 1/√(τ/2) ≤ 2/u := by
      rw [le_div_iff₀ hu,div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr (by positivity))]
      linarith
    have he : x/2+2 ≤ 16*exp (x^2/64) := by
      nlinarith [Real.add_one_le_exp (x^2/64),sq_nonneg (x-1)]
    have htu : 2*t = x/2/u := by dsimp [t,x]; rw [← hut]; field_simp; ring
    calc
      F ≤ x/2/u + 2/u := by dsimp [F]; rw [htu]; linarith
      _ = (x/2+2)/u := (add_div ..).symm
      _ ≤ _ := (div_le_div_of_nonneg_right he hu.le).trans_eq (by ring)
  have hn' : (ss.length:ℝ) ≤ 2 := by exact_mod_cast hn
  have hFp : F^ss.length ≤ ((16/u)^ss.length)*exp (r^2/(32*τ)) := by
    apply (pow_le_pow_left₀ (by dsimp [F]; positivity) hF ss.length).trans
    rw [mul_pow,← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
    rw [← show x^2/32=r^2/(32*τ) by rw [hx2]; ring]
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg x)]
  have hmass : -μ^2*τ-r^2/(8*τ)+r^2/(32*τ) ≤ -μ*r/8-(r^2/32)/τ := by
    field_simp [hτ]
    nlinarith [sq_nonneg (4*μ*τ-r/4),sq_nonneg r]
  have huH : (16/u)^ss.length * H =
      (16:ℝ)^ss.length*(√(π/8))^d * τ^(-((d:ℝ)+ss.length)/2) := by
    rw [show -((d:ℝ)+ss.length)/2 = -((1/2:ℝ)*ss.length) + -((1/2:ℝ)*d) by ring,
      Real.rpow_add hτ,Real.rpow_neg hτ.le,Real.rpow_neg hτ.le,Real.rpow_mul_natCast hτ.le,
      Real.rpow_mul_natCast hτ.le,← Real.sqrt_eq_rpow]
    dsimp [H,u]
    rw [show π/(8*τ)=(π/8)/τ by ring,Real.sqrt_div (by positivity),div_pow,div_pow]
    ring
  calc
    _ ≤ exp (-μ^2*τ)*(F^ss.length * H * exp (-r^2/(8*τ))) :=
      mul_le_mul_of_nonneg_left hheat (exp_pos _).le
    _ ≤ exp (-μ^2*τ)*((((16/u)^ss.length)*exp (r^2/(32*τ))) * H * exp (-r^2/(8*τ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hFp (by dsimp [H]; positivity)) (exp_pos _).le) (exp_pos _).le
    _ = ((16/u)^ss.length * H)*exp (-μ^2*τ-r^2/(8*τ)+r^2/(32*τ)) := by
      rw [sub_eq_add_neg,exp_add,exp_add,← neg_div]; ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hmass)
        (show 0 ≤ (16/u)^ss.length * H by dsimp [H]; positivity)
      refine hh.trans_eq ?_
      rw [huH,show -μ*r/8-(r^2/32)/τ = (-μ*r/8)+(-(r^2/32)/τ) by ring,exp_add]
      dsimp [r]
      ring

end
end RFHeisenberg.KilledWalk
