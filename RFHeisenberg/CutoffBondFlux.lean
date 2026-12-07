import RFHeisenberg.FifthAngularCutoff
import RFHeisenberg.PinnedIncidenceMass

/-! Effect of rejecting a local correction on the angular mean flux of one physical bond. -/

namespace RFHeisenberg
open MeasureTheory Real
noncomputable section
variable {d N : ℕ}

/-- Angular mean of the flux induced by specified site corrections. -/
def correctionBondFlux (F : Site d N → ℝ → ℝ) (e : PinnedEdgeSlot d N) :=
  endpointMean (fun s => (1+deriv (F e.1) s)*sin (pinnedGradient (fun x => F x s) e))

/-- Average flux at a pinned bond before the local smallness test. -/
def uncutLocalBondFlux (μ t : ℝ) (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) :=
  correctionBondFlux (fun x => localAngleCorrection μ t r x g) e

private theorem cutoff_slope (μ t : ℝ) {δ : ℝ} (hδ : 0≤δ) (r : ℕ)
    (x : Site d N) (g : Field d N) (s : ℝ) :
    |deriv (acceptedLocalCorrection μ t δ r x g) s| ≤ δ := by
  classical
  unfold acceptedLocalCorrection
  split_ifs with h
  · obtain ⟨a,b,ha,hb,hab⟩ := h
    linarith only [ha s,hb s,hab,abs_nonneg (localAngleCorrection μ t r x g s)]
  · simpa using hδ

private theorem flux_lipschitz (D D' z z' : ℝ) :
    |(1+D)*sin z-(1+D')*sin z'| ≤ (1+|D|)*|z-z'|+|D-D'| := by
  have hs : |sin z-sin z'| ≤ |z-z'| := by
    simpa only [Real.norm_eq_abs,one_mul] using
      (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le (f:=sin)
        (fun x _ => differentiableAt_sin) (C:=1)
        (fun x _ => by simpa [(hasDerivAt_sin x).deriv] using abs_cos_le_one x)
        (Set.mem_univ z') (Set.mem_univ z)
  rw [show (1+D)*sin z-(1+D')*sin z' = (1+D)*(sin z-sin z')+(D-D')*sin z' by ring]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_mul (by simpa using abs_add_le (1:ℝ) D) hs
    (abs_nonneg _) (by positivity)) (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

theorem flux_mean_bound (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    {K : ℝ} (h : ∀ s, |f s-g s| ≤ K) : |endpointMean f-endpointMean g| ≤ K := by
  have hp : 0<endpointPeriod := by unfold endpointPeriod; positivity
  simp only [endpointMean,← sub_div,← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos hp] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=endpointPeriod)
      (f:=fun s => f s-g s) (C:=K) (fun s _ => by simpa only [Real.norm_eq_abs] using h s)

/-- Uniform angular value and derivative errors give a bound on the physical
mean flux using only the base site and the absolute incidence row. -/
theorem physical_flux_replacement (hd : 0<d) (μ t : ℝ) {δ : ℝ} (hδ : 0≤δ)
    (r : ℕ) (e : PinnedEdgeSlot d N) (g : Field d N) (F : Site d N → ℝ → ℝ)
    (hF : ∀ x, ContDiff ℝ 1 (F x)) (E : Site d N → ℝ)
    (herr : ∀ x s, |acceptedLocalCorrection μ t δ r x g s-F x s|≤E x ∧
      |deriv (acceptedLocalCorrection μ t δ r x g) s-deriv (F x) s|≤E x) :
    |physicalCorrectedBondFlux μ t δ r e g-correctionBondFlux F e| ≤
      (1+δ)*(∑ x, |pinnedIncidence d N e x| * E x)+E e.1 := by
  let A (x : Site d N) := acceptedLocalCorrection μ t δ r x g
  let grad (G : Site d N → ℝ → ℝ) (s : ℝ) := pinnedGradient (fun x => G x s) e
  have smooth (G : Site d N → ℝ → ℝ) (hs : ∀ x, ContDiff ℝ 1 (G x)) :
      Continuous (fun s => (1+deriv (G e.1) s)*sin (grad G s)) := by
    have hh : Continuous (grad G) := by
      dsimp only [grad]
      simp only [←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct]
      exact continuous_finset_sum _ fun x _ => continuous_const.mul (hs x).continuous
    exact (continuous_const.add ((hs e.1).continuous_deriv (by simp))).mul (continuous_sin.comp hh)
  apply flux_mean_bound _ _ (smooth A fun x => acceptedLocalCorrection_C1 hd ..) (smooth F hF)
  intro s
  have hg : |grad A s-grad F s| ≤ ∑ x, |pinnedIncidence d N e x| * E x := by
    simp only [grad,←pinnedIncidence_mulVec,Matrix.mulVec,dotProduct,←Finset.sum_sub_distrib,←mul_sub]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum fun x _ => (le_of_eq (abs_mul ..)).trans
      (mul_le_mul_of_nonneg_left (herr x s).1 (abs_nonneg _))
  have hD := cutoff_slope μ t hδ r e.1 g s
  exact (flux_lipschitz ..).trans (add_le_add (mul_le_mul (add_le_add_left hD 1) hg
    (abs_nonneg _) (by positivity)) (herr e.1 s).2)

theorem physical_flux_replacement_moment (hd : 0<d) (μ t : ℝ) {δ : ℝ} (hδ : 0≤δ)
    (r : ℕ) (e : PinnedEdgeSlot d N) (v : ℕ) (a ε : ℝ)
    (F : Site d N → Field d N → ℝ → ℝ) (hF : ∀ x g, ContDiff ℝ 1 (F x g))
    (H : ∀ x, ∃ Z : Field d N → ℝ, Continuous Z ∧ (∀ g, 0≤Z g) ∧
      (∀ g s, |acceptedLocalCorrection μ t δ r x g s-F x g s|≤ε*Z g ∧
        |deriv (acceptedLocalCorrection μ t δ r x g) s-deriv (F x g) s|≤ε*Z g) ∧
      (∫ g, (Z g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ a) :
    ∃ Y : Field d N → ℝ, Continuous Y ∧ (∀ g, 0≤Y g) ∧
      (∀ g, |physicalCorrectedBondFlux μ t δ r e g-correctionBondFlux (fun x => F x g) e|≤ε*Y g) ∧
      (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ ((1+2*(1+δ))*max 1 a)^(2*v+2) := by
  classical
  let n := 2*v+2
  have hn : 0<n := by dsimp [n]; omega
  let K := max 1 a
  have hK : 1≤K := le_max_left ..
  have hK₀ := zero_le_one.trans hK
  have hpow : a≤K^n := (le_max_right 1 a).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hK hn)
  choose Z hcont hpos herror hmom using H
  let b (x : Site d N) := (1+δ)*|pinnedIncidence d N e x|+(if x=e.1 then 1 else 0)
  have hb (x) : 0≤b x := by dsimp [b]; positivity
  let Y (g : Field d N) := ∑ x, b x * Z x g
  refine ⟨Y,continuous_finset_sum _ (fun x _ => continuous_const.mul (hcont x)),
    fun g => Finset.sum_nonneg (fun x _ => mul_nonneg (hb x) (hpos x g)),?_,?_⟩
  · intro g
    apply (physical_flux_replacement hd μ t hδ r e g _
      (fun x => hF x g) (fun x => ε*Z x g)
      (fun x s => herror x g s)).trans_eq
    simp_rw [mul_left_comm (|pinnedIncidence d N e _|) ε,← Finset.mul_sum]
    simp [Y,b,add_mul,ite_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    ring
  · let ν := squareFieldLaw (Site d N) 1
    have h (x) : (∫ g, (b x*Z x g)^n ∂ν) ≤ (b x*K)^n := by
      simp only [mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((hmom x).trans hpow) (pow_nonneg (hb x) _)
    have hs := moment_sum_le ν n hn (fun x g => b x*Z x g) (fun x => b x*K)
      (fun x => mul_nonneg (hb x) hK₀) (fun x g => mul_nonneg (hb x) (hpos x g))
      (fun x => integrable_continuous_square (by norm_num) ((continuous_const.mul (hcont x)).pow n)) h
    rw [←Finset.sum_mul] at hs
    apply hs.trans
    apply pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun x _ => hb x) hK₀)
    apply mul_le_mul_of_nonneg_right _ hK₀
    simp only [b,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    linarith only [mul_le_mul_of_nonneg_left (pinnedIncidence_row_mass e) (show 0≤1+δ by positivity)]

/-- The cutoff error has fifth order, with all fixed even moments uniform in the
site, the bond, the localization radius and the box on the mass window. -/
theorem physical_cutoff_bond_flux_error (d : ℕ) (hd : 5≤d) {δ : ℝ} (hδ : 0<δ)
    (v : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {N : ℕ} {μ t : ℝ}, 0<μ → μ≤1 → 1≤μ*N → 0≤t → t≤1 →
      ∀ (r : ℕ) (e : PinnedEdgeSlot d N), ∃ Y : Field d N → ℝ,
        Continuous Y ∧ (∀ g, 0≤Y g) ∧
        (∀ g, |physicalCorrectedBondFlux μ t δ r e g-uncutLocalBondFlux μ t r e g|≤t^5*Y g) ∧
        (∫ g, (Y g)^(2*v+2) ∂squareFieldLaw (Site d N) 1) ≤ C := by
  obtain ⟨a,ha,H⟩ := physical_fifth_cutoff_error d hd hδ v
  refine ⟨((1+2*(1+δ))*max 1 a)^(2*v+2),by positivity,?_⟩
  intro N μ t hm hm₁ hN ht ht₁ r e
  exact physical_flux_replacement_moment (by omega) μ t hδ.le r e v a (t^5)
    (localAngleCorrection μ t r) (localAngleCorrection_C1 (by omega) μ t r) (H hm hm₁ hN ht ht₁ r)

end
end RFHeisenberg
