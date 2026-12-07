import RFHeisenberg.BlockLocalVariance
import RFHeisenberg.EndpointPrimitives
import Mathlib.Probability.ConditionalProbability

/-! Centering and fixed even moments commute with the required uniform
angular averaging bounds. The joint integrability is derived from the actual
compact supports of the two laws. -/
namespace RFHeisenberg
open Real MeasureTheory ProbabilityTheory Set
noncomputable section
variable {d N : ℕ}

def angularAverageLaw := cond volume (Ioc (0:ℝ) endpointPeriod)

private instance : IsProbabilityMeasure angularAverageLaw := by
  apply cond_isProbabilityMeasure_of_finite
  · simp only [Real.volume_Ioc,sub_zero,ENNReal.ofReal_ne_zero_iff];unfold endpointPeriod;positivity
  · simp [Real.volume_Ioc]

theorem integral_angularAverageLaw (f : ℝ → ℝ) :
    (∫ s, f s ∂angularAverageLaw)=endpointMean f := by
  have hp : 0<endpointPeriod := by unfold endpointPeriod;positivity
  simp only [angularAverageLaw,ProbabilityTheory.cond,integral_smul_measure,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le,smul_eq_mul,endpointMean,
    intervalIntegral.integral_of_le hp.le,div_eq_inv_mul]

private theorem product_angular_integrable (f : Field d N × ℝ → ℝ) (hf : Continuous f) :
    Integrable f ((squareFieldLaw (Site d N) 1).prod angularAverageLaw) := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let K := Icc (fun (_ : Site d N) (_ : Fin 2) => (-1:ℝ)) (fun _ _ => 1)
  have hK : ∀ᵐ g ∂ν, g∈K := by
    filter_upwards [ae_field_in_square (Site d N) (by norm_num : (0:ℝ)<1)] with g hg
    exact ⟨fun i j => (hg i j).1,fun i j => (hg i j).2⟩
  have hS : ∀ᵐ s ∂angularAverageLaw, s∈Icc (0:ℝ) endpointPeriod := by
    apply ae_cond_of_forall_mem measurableSet_Ioc
    exact fun x hx => ⟨hx.1.le,hx.2⟩
  have hB := (((show IsCompact K from isCompact_Icc).prod (isCompact_Icc (a:=(0:ℝ)) (b:=endpointPeriod))).image hf.norm).bddAbove
  obtain ⟨B,hB⟩ := hB
  apply Integrable.of_bound hf.aestronglyMeasurable B
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=angularAverageLaw)).ae hK,
    (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=angularAverageLaw)).ae hS] with gs hg hs
  exact hB (mem_image_of_mem _ ⟨hg,hs⟩)

/-- An anglewise moment estimate passes to the centered angular mean,
without an angle net or a field-dependent choice of angle. -/
theorem centered_angular_mean_moment (f : Field d N × ℝ → ℝ) (hf : Continuous f)
    (p : ℕ) (hp : Even p) {B : ℝ}
    (H : ∀ s : ℝ, (∫ g, (f (g,s)-∫ h, f (h,s) ∂squareFieldLaw (Site d N) 1)^p
      ∂squareFieldLaw (Site d N) 1) ≤ B) :
    (∫ g, (endpointMean (fun s => f (g,s))-
      ∫ h, endpointMean (fun s => f (h,s)) ∂squareFieldLaw (Site d N) 1)^p
      ∂squareFieldLaw (Site d N) 1)≤B := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let m (s : ℝ) := ∫ h, f (h,s) ∂ν
  have hm : Continuous m := by
    let K := Icc (fun (_ : Site d N) (_ : Fin 2) => (-1:ℝ)) (fun _ _ => 1)
    have hk : ∀ᵐ g ∂ν, g∈K := by
      filter_upwards [ae_field_in_square (Site d N) (by norm_num : (0:ℝ)<1)] with g hg
      exact ⟨fun i j => (hg i j).1,fun i j => (hg i j).2⟩
    have h := continuous_parametric_integral_of_continuous (μ:=ν) (f:=fun s g => f (g,s))
      (hf.comp continuous_swap) (show IsCompact K from isCompact_Icc)
    rwa [Measure.restrict_eq_self_of_ae_mem hk] at h
  let F (gs : Field d N × ℝ) := f gs-m gs.2
  have hF : Continuous F := hf.sub (hm.comp continuous_snd)
  have hfi := product_angular_integrable f hf
  have hpow := product_angular_integrable (fun gs => (F gs)^p) (hF.pow p)
  have he : (∫ h, endpointMean (fun s => f (h,s)) ∂ν) = ∫ s, m s ∂angularAverageLaw := by
    simp_rw [←integral_angularAverageLaw]
    exact integral_integral_swap hfi
  rw [he]
  have hInt {u : ℝ → ℝ} (hu : Continuous u) : Integrable u angularAverageLaw := by
    have H := product_angular_integrable (d:=d) (N:=N) (fun gs => u gs.2) (hu.comp continuous_snd)
    simpa [ν] using H.integral_prod_right
  have hpoint (g : Field d N) : (endpointMean (fun s => f (g,s))-∫ s, m s ∂angularAverageLaw)^p ≤
      ∫ s, (F (g,s))^p ∂angularAverageLaw := by
    have hg : Continuous (fun s => f (g,s)) := hf.comp (continuous_const.prodMk continuous_id)
    have hfg := hF.comp ((continuous_const (y:=g)).prodMk continuous_id)
    have h := hp.convexOn_pow (𝕜:=ℝ) |>.map_integral_le (continuous_pow p).continuousOn isClosed_univ
      (Filter.Eventually.of_forall (fun s => mem_univ (F (g,s)))) (hInt hfg) (hInt (hfg.pow p))
    rw [←integral_angularAverageLaw,←integral_sub (hInt hg) (hInt hm)]
    exact h
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun g => hp.pow_nonneg _))
    hpow.integral_prod_left (Filter.Eventually.of_forall hpoint)).trans
  rw [integral_integral_swap hpow]
  have H' (s : ℝ) : (∫ g, F (g,s)^p ∂ν)≤B := H s
  simpa using integral_mono hpow.integral_prod_right (integrable_const B) H'

end
end RFHeisenberg
