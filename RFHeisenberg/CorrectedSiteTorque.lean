import RFHeisenberg.FullReadCorrection
import RFHeisenberg.FifthAngularCutoff
import RFHeisenberg.TorqueStability

/-! Actual conditioned and thresholded massless torque on both parameter
choices used in the proof. The bound is uniform in the angle of evaluation. -/
namespace RFHeisenberg
open Real MeasureTheory
noncomputable section
variable {d N : ℕ}

theorem budget_sum_moment {ν : Measure (Field d N)} (v : ℕ) {X Y : Field d N → ℝ}
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : ∀ g, 0≤X g) (hy : ∀ g, 0≤Y g)
    (hi : Integrable (fun g => (X g)^(2*v+2)) ν) (hj : Integrable (fun g => (Y g)^(2*v+2)) ν)
    (hX : (∫ g, (X g)^(2*v+2) ∂ν)≤a) (hY : (∫ g, (Y g)^(2*v+2) ∂ν)≤b) :
    (∫ g, (X g+Y g)^(2*v+2) ∂ν)≤2^(2*v+2)*(a+b) := by
  let n := 2*v+2
  have h (g) : (X g+Y g)^n≤2^n*((X g)^n+(Y g)^n) := by
    have hh : X g+Y g≤2*max (X g) (Y g) := by linarith only [le_max_left (X g) (Y g),le_max_right (X g) (Y g)]
    have H := pow_le_pow_left₀ (add_nonneg (hx g) (hy g)) hh n
    rw [mul_pow] at H
    apply H.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    rcases le_total (X g) (Y g) with H|H
    · rw [max_eq_right H];exact le_add_of_nonneg_left (pow_nonneg (hx g) n)
    · rw [max_eq_left H];exact le_add_of_nonneg_right (pow_nonneg (hy g) n)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun g => pow_nonneg (add_nonneg (hx g) (hy g)) _))
    ((hi.add hj).const_mul ((2:ℝ)^n)) (Filter.Eventually.of_forall h)).trans
  simp only [integral_const_mul,Pi.add_apply,integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add hX hY) (by positivity)

/-- If the read covers the box, its contribution is exactly zero. -/
theorem accepted_minus_raw_response (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ g s, |acceptedLocalCorrection μ t δ r x g s-rawAngleCorrection μ t x g s| ≤
        (t^5+if N≤r then 0 else t*exp (-(μ/256*r)))*Y g ∧
        |deriv (acceptedLocalCorrection μ t δ r x g) s-deriv (rawAngleCorrection μ t x g) s| ≤
        (t^5+if N≤r then 0 else t*exp (-(μ/256*r)))*Y g) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  obtain ⟨b,hb,Hb⟩ := full_read_correction_error d hd v
  obtain ⟨c,hc,Hc⟩ := physical_fifth_cutoff_error d hd hδ v
  refine ⟨2^(2*v+2)*(c+b),by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ r x
  obtain ⟨U,hU,U₀,HU,IU⟩ := Hb hm hμ hN ht ht₁ r x
  obtain ⟨W,hW,W₀,HW,IW⟩ := Hc hm hμ hN ht ht₁ r x
  refine ⟨fun g => W g+U g,hW.add hU,fun g => add_nonneg (W₀ g) (U₀ g),?_,?_⟩
  · intro g s
    by_cases hr : N≤r
    · have h := HW g s
      rw [localAngleCorrection_full_box μ t x hr g] at h
      have H := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (U₀ g) (a:=W g)) (pow_nonneg ht 5)
      simpa only [if_pos hr,add_zero] using And.intro (h.1.trans H) (h.2.trans H)
    · rw [if_neg hr]
      have hp := mul_nonneg (pow_nonneg ht 5) (U₀ g)
      have hq := mul_nonneg (mul_nonneg ht (exp_pos (-(μ/256*r))).le) (W₀ g)
      have combine (a b c : ℝ) (hw : |a-b| ≤ t^5*W g) (hu : |c-b| ≤ t*exp (-(μ/256*r))*U g) :
          |a-c| ≤ (t^5+t*exp (-(μ/256*r)))*(W g+U g) := by
        apply (abs_sub_le a b c).trans
        rw [abs_sub_comm b c]
        exact (add_le_add hw hu).trans (by linarith only [hp,hq])
      exact ⟨combine _ _ _ (HW g s).1 (HU g s).1,combine _ _ _ (HW g s).2 (HU g s).2⟩
  · exact budget_sum_moment v hc hb W₀ U₀ (integrable_continuous_square (by norm_num) (hW.pow _))
      (integrable_continuous_square (by norm_num) (hU.pow _)) IW IU

def siteTorqueErrorScale (N r : ℕ) (μ t : ℝ) :=
  t^5+t*μ^2+(if N≤r then 0 else t*exp (-(μ/256*r)))

theorem corrected_massless_torque (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ) (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
    ∀ (r : ℕ) (x : Site d N), ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g,0≤Y g) ∧
      (∀ (g : Field d N), (∀ i, |g x i|≤1) → ∀ s,
        |masslessAngularStationarity g t s (fun y => acceptedLocalCorrection μ t δ r y g s) x-t^4*meanFourthTorque μ s x| ≤
          siteTorqueErrorScale N r μ t*Y g) ∧ (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1)≤C := by
  obtain ⟨A,hA,Ha⟩ := physical_raw_torque_all_angles
  obtain ⟨a,ha,H⟩ := rawTorqueAmplitude_moment d hd hA v
  obtain ⟨b,hb,G⟩ := accepted_minus_raw_response d hd hδ v
  let n := 2*v+2
  let K := ((6*(d:ℝ)+2)*max 1 b)^n
  have hK : 0≤K := by dsimp [K];positivity
  refine ⟨2^n*(K+a),by positivity,?_⟩
  intro N μ t hm hμ hN ht ht₁ r x
  choose L hL L₀ HL IL using G hm hμ hN ht ht₁ r
  let W (g : Field d N) := ∑ y, torqueReplacementWeight x y*L y g
  let U := rawTorqueAmplitude A μ x
  have W₀ g : 0≤W g := Finset.sum_nonneg (fun y _ => mul_nonneg (torqueReplacementWeight_nonneg ..) (L₀ y g))
  have U₀ (g : Field d N) : 0≤U g := mul_nonneg (by positivity)
    (pow_nonneg (zero_le_one.trans (torqueNeighborhood_bounds hA μ x g).1) 5)
  have hW : Continuous W := continuous_finset_sum _ (fun y _ => continuous_const.mul (hL y))
  have hU : Continuous U := rawTorqueAmplitude_continuous hd A μ x
  refine ⟨fun g => W g+U g,hW.add hU,fun g => add_nonneg (W₀ g) (U₀ g),?_,?_⟩
  · intro g hg s
    let V y := rawAngleCorrection μ t y g s
    let Z y := acceptedLocalCorrection μ t δ r y g s
    let tail := if N≤r then (0:ℝ) else t*exp (-(μ/256*r))
    have htail : 0≤tail := by dsimp only [tail];split <;> positivity
    have hp := massless_torque_replacement g x hg (t:=t) (by simpa only [abs_of_nonneg ht] using ht₁) s Z V
    have Hx := (Ha (by omega : 0<d) hm hμ ht ht₁ g x hg s).2
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left (HL y g s).1
      (torqueReplacementWeight_nonneg x y))
    have hh : (∑ y, torqueReplacementWeight x y*|Z y-V y|) ≤ (t^5+tail)*W g := by
      apply hsum.trans_eq
      simp only [W,tail,Finset.mul_sum,mul_left_comm]
    apply (abs_sub_le _ (masslessAngularStationarity g t s V x) _).trans
    apply (add_le_add (hp.trans hh) Hx).trans
    change (t^5+tail)*W g+(t^5+t*μ^2)*U g≤(t^5+t*μ^2+tail)*(W g+U g)
    nlinarith only [mul_nonneg (mul_nonneg ht (sq_nonneg μ)) (W₀ g),mul_nonneg htail (U₀ g)]
  · exact budget_sum_moment v hK ha W₀ U₀ (integrable_continuous_square (by norm_num) (hW.pow _))
      (integrable_continuous_square (by norm_num) (hU.pow _)) (local_weighted_moments x v L hL L₀ hb IL) (H hm hμ hN x)

end
end RFHeisenberg
