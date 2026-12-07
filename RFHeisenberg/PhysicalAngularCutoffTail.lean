import RFHeisenberg.RawAngularMajorant
import RFHeisenberg.PhysicalAngleTransfer

/-! # Threshold failure and displacement of the physical finite-read angular transform -/
namespace RFHeisenberg
open Real MeasureTheory Filter Set
noncomputable section
variable {d N : ℕ}

def localAngleBudget (A μ : ℝ) (r : ℕ) (x : Site d N) (g : Field d N) :=
  ∫ h, rawAngleBudget A μ x (readBallField x r g h) ∂squareFieldLaw (Site d N) 1

theorem localAngleBudget_moment (d : ℕ) (hd : 5≤d) {A : ℝ} (hA : 0≤A) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ : ℝ}, 0<μ → μ≤1 → 1≤μ*N → ∀ (r : ℕ) (x : Site d N),
    (∫ g, (localAngleBudget A μ r x g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨C,hC,H⟩ := rawAngleBudget_moment d hd hA v
  exact ⟨C,hC,fun hm h₁ hN r x =>
    (readBall_nonnegative_moment x r _ _ (rawAngleBudget_continuous hd A _ x)
      (rawAngleBudget_nonneg hA _ x)).trans (H hm h₁ hN x)⟩

theorem localAngleCorrection_majorized :
    ∃ A : ℝ, 0≤A ∧ ∀ {d N : ℕ}, 5≤d → ∀ (μ : ℝ) {t : ℝ}, 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N) (g : Field d N) (s : ℝ),
      |localAngleCorrection μ t r x g s| ≤ t*localAngleBudget A μ r x g ∧
      |deriv (localAngleCorrection μ t r x g) s| ≤ t*localAngleBudget A μ r x g := by
  obtain ⟨A,hA,H⟩ := rawAngleCorrection_majorized
  refine ⟨A,hA,?_⟩
  intro d N hd μ t ht ht₁ r x g s
  let ν := squareFieldLaw (Site d N) 1
  let f (z : ℝ) (h : Field d N) := rawAngleCorrection μ t x (readBallField x r g h) z
  let B (h : Field d N) := rawAngleBudget A μ x (readBallField x r g h)
  have hr : Continuous (readBallField x r g) := by
    apply continuous_pi
    intro y;by_cases hy : responseRadius x y≤r <;> simp [readBallField,hy,continuous_const,continuous_apply]
  have hiB : Integrable B ν := integrable_continuous_square (by norm_num) ((rawAngleBudget_continuous hd A μ x).comp hr)
  have hi (z) : Integrable (f z) ν := integrable_continuous_square (by norm_num)
    ((rawAngleCorrection_field_continuous (by omega) μ t z x).comp hr)
  have hC : 0≤t*localAngleBudget A μ r x g :=
    mul_nonneg ht (integral_nonneg (fun _ => rawAngleBudget_nonneg hA ..))
  constructor
  · change |∫ h, f s h ∂ν|≤_
    have hp : ∀ᵐ h ∂ν, ‖f s h‖≤t*B h := Eventually.of_forall (fun h => (H μ ht ht₁ x _ s).1)
    exact (norm_integral_le_of_norm_le (hiB.const_mul t) hp).trans_eq (integral_const_mul ..)
  · apply norm_deriv_le_of_lip' (f:=localAngleCorrection μ t r x g) (x₀:=s) hC
    apply Eventually.of_forall
    intro z
    have hpoint (h : Field d N) : |f z h-f s h|≤(t*B h)*|z-s| := by
      have hd' := rawAngleCorrection_angle_differentiable (by omega) μ t (readBallField x r g h) x
      exact (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun a _ => hd' a) (fun a _ => (H μ ht ht₁ x _ a).2) (Set.mem_univ s) (Set.mem_univ z)
    change |(∫ h, f z h ∂ν)-(∫ h, f s h ∂ν)|≤_
    rw [← integral_sub (hi z) (hi s)]
    apply (norm_integral_le_of_norm_le (f:=fun h => f z h-f s h)
      ((hiB.const_mul t).mul_const |z-s|) (Eventually.of_forall hpoint)).trans_eq
    simp only [integral_mul_const,integral_const_mul,Real.norm_eq_abs]
    rfl

theorem physical_angular_cutoff_tail (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0<t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), (squareFieldLaw (Site d N) 1).real
      {g | ¬angularCutoffPasses (localAngleCorrection μ t r x g) δ} ≤ C*t^(2*v+2) := by
  obtain ⟨A,hA,H⟩ := localAngleCorrection_majorized
  obtain ⟨b,hb,hB⟩ := localAngleBudget_moment d hd hA v
  let n := 2*v+2
  refine ⟨(2/δ)^n*b,by positivity,?_⟩
  intro N μ t hm h₁ hN ht ht₁ r x
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let B := localAngleBudget A μ r x
  have hpos (g) : 0≤B g := integral_nonneg fun _ => rawAngleBudget_nonneg hA ..
  have hc : Continuous B := readBall_mean_continuous x r _ (rawAngleBudget_continuous hd A μ x)
  have hbad : {g | ¬angularCutoffPasses (localAngleCorrection μ t r x g) δ} ⊆
      {g | δ^n≤((2*t)*B g)^n} := by
    intro g hg
    have hgt : δ≤2*t*B g := by
      by_contra! hp
      apply hg
      exact ⟨t*B g,t*B g,fun s => (H hd μ ht.le ht₁ r x g s).1,
        fun s => (H hd μ ht.le ht₁ r x g s).2,by linarith only [hp]⟩
    exact pow_le_pow_left₀ hδ.le hgt n
  have hi : Integrable (fun g => ((2*t)*B g)^n) ν :=
    integrable_continuous_square (by norm_num) ((continuous_const.mul hc).pow _)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ:=ν)
    (Eventually.of_forall (fun g => pow_nonneg (mul_nonneg (by positivity) (hpos g)) n)) hi (δ^n)
  have h₂ : δ^n*ν.real {g | ¬angularCutoffPasses (localAngleCorrection μ t r x g) δ} ≤ (2*t)^n*b := by
    apply (mul_le_mul_of_nonneg_left (measureReal_mono hbad) (pow_nonneg hδ.le n)).trans
    apply hmark.trans
    simp only [mul_pow (2*t),integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB hm h₁ hN r x) (by positivity)
  apply (le_div_iff₀' (pow_pos hδ n)).mpr h₂ |>.trans_eq
  change (2*t)^n*b/δ^n=(2/δ)^n*b*t^n
  rw [mul_pow,div_pow]
  ring

/-- Both the rejected correction and its derivative cost a cubic term
with arbitrary uniform moments, on every sample and at every angle. -/
theorem physical_angular_cutoff_error (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ g s,
        |acceptedLocalCorrection μ t δ r x g s-localAngleCorrection μ t r x g s| ≤ t^3*Y g ∧
        |deriv (acceptedLocalCorrection μ t δ r x g) s-deriv (localAngleCorrection μ t r x g) s| ≤ t^3*Y g) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  obtain ⟨A,hA,H⟩ := localAngleCorrection_majorized
  obtain ⟨b,hb,hB⟩ := localAngleBudget_moment d hd hA (3*v+2)
  let n := 2*v+2
  let c := (2/δ)^2
  have hc : 0≤c := sq_nonneg _
  refine ⟨c^n*b,by positivity,?_⟩
  intro N μ t hm h₁ hN ht ht₁ r x
  let B := localAngleBudget A μ r x
  have h₀ (g) : 0≤B g := integral_nonneg fun _ => rawAngleBudget_nonneg hA ..
  have hcont : Continuous B := readBall_mean_continuous x r _ (rawAngleBudget_continuous hd A μ x)
  refine ⟨fun g => c*(B g)^3,continuous_const.mul (hcont.pow 3),fun g => mul_nonneg hc (pow_nonneg (h₀ g) _),?_,?_⟩
  · intro g s
    classical
    unfold acceptedLocalCorrection
    split_ifs with hg
    · simp only [sub_self,abs_zero]
      have hy := mul_nonneg (pow_nonneg ht 3) (mul_nonneg hc (pow_nonneg (h₀ g) 3))
      exact ⟨hy,hy⟩
    · have hgt : δ≤2*(t*B g) := by
        by_contra! hh
        apply hg
        exact ⟨t*B g,t*B g,fun s => (H hd μ ht ht₁ r x g s).1,
          fun s => (H hd μ ht ht₁ r x g s).2,by linarith only [hh]⟩
      have hone : (1:ℝ)≤(2/δ)*(t*B g) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hδ,one_mul]
        exact hgt
      have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hone) (mul_nonneg ht (h₀ g))
      have hp : t*B g ≤ t^3*(c*(B g)^3) := by
        simpa only [mul_one] using hh.trans_eq (by dsimp [c];ring)
      simpa only [zero_sub,abs_neg,deriv_const] using
        And.intro ((H hd μ ht ht₁ r x g s).1.trans hp) ((H hd μ ht ht₁ r x g s).2.trans hp)
  · have hn : 3*n = 2*(3*v+2)+2 := by dsimp [n];omega
    change (∫ g, (c*(B g)^3)^n ∂_)≤_
    simp only [mul_pow,← pow_mul,hn,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB hm h₁ hN r x) (pow_nonneg hc _)

/-- A sample-dependent majorant controls the physical displacement at once
for all input configurations, including every field-selected minimizer. -/
theorem correctedConfig_mean_displacement (d : ℕ) (hd : 5≤d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (δ : ℝ) (r : ℕ), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ (g : Field d N) (a : Config d N),
        (∑ x, (dist (correctedConfig μ t δ r g a x) (a x))^2)/(N:ℝ)^d ≤ Y g) ∧
      (∫ g, Y g ∂squareFieldLaw (Site d N) 1) ≤ C*t^2 := by
  obtain ⟨A,hA,H⟩ := localAngleCorrection_majorized
  obtain ⟨C,hC,hB⟩ := localAngleBudget_moment d hd hA 0
  refine ⟨C,hC,?_⟩
  intro N μ t hm h₁ hN ht ht₁ δ r
  let B (x : Site d N) := localAngleBudget A μ r x
  let Y (g : Field d N) := (∑ x, (t*B x g)^2)/(N:ℝ)^d
  have hBc x : Continuous (B x) := readBall_mean_continuous x r _ (rawAngleBudget_continuous hd A μ x)
  have hpos (x) (g : Field d N) : 0≤B x g := integral_nonneg fun _ => rawAngleBudget_nonneg hA ..
  have hY : Continuous Y := (continuous_finset_sum _
    (fun x _ => (continuous_const.mul (hBc x)).pow 2)).div_const _
  refine ⟨Y,hY,fun g => div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity),?_,?_⟩
  · intro g a
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    apply pow_le_pow_left₀ dist_nonneg
    have hu : ∀ s, |acceptedLocalCorrection μ t δ r x g s|≤t*B x g := by
      intro s
      classical
      unfold acceptedLocalCorrection
      split_ifs
      · exact (H hd μ ht ht₁ r x g s).1
      · simpa only [abs_zero] using mul_nonneg ht (hpos x g)
    rw [dist_eq_norm]
    simp only [correctedConfig,angularChange,add_sub_cancel_left]
    exact QuotientAddGroup.norm_mk_le_norm.trans (hu _)
  · let ν := squareFieldLaw (Site d N) 1
    have hi (x : Site d N) : Integrable (fun g => (t*B x g)^2) ν :=
      integrable_continuous_square (by norm_num) ((continuous_const.mul (hBc x)).pow _)
    have hn : 0<N := by
      by_contra! h
      have he : N=0 := by omega
      simp [he] at hN
      linarith only [hN]
    have hx (x : Site d N) : (∫ g, (t*B x g)^2 ∂ν) ≤ t^2*C := by
      simp only [mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB hm h₁ hN r x) (sq_nonneg _)
    change (∫ g, (∑ x, (t*B x g)^2)/(N:ℝ)^d ∂ν) ≤ _
    rw [integral_div,integral_finset_sum Finset.univ (fun x _ => hi x)]
    apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) d)).mpr
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hx x)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Site,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow]
    ring

end
end RFHeisenberg
