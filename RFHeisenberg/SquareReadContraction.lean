import RFHeisenberg.LocalFirstResponse
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! # Integrating out the exterior of a read ball contracts all integer moments -/
namespace RFHeisenberg
open MeasureTheory Set
noncomputable section
variable {d N : ℕ}

theorem readBallField_measurePreserving (x : Site d N) (r : ℕ) {t : ℝ} (ht : 0<t) :
    let ν := squareFieldLaw (Site d N) t
    MeasurePreserving (fun p : Field d N × Field d N => readBallField x r p.1 p.2)
      (ν.prod ν) ν := by
  let m := fieldSiteLaw t
  letI : IsProbabilityMeasure m := isProbabilityMeasure_fieldSiteLaw ht
  let select (y : Site d N) : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
    if responseRadius x y≤r then Prod.fst else Prod.snd
  have hs (y : Site d N) : MeasurePreserving (select y) (m.prod m) m := by
    by_cases h : responseRadius x y≤r
    · simpa only [select,if_pos h] using (measurePreserving_fst (μ:=m) (ν:=m))
    · simpa only [select,if_neg h] using (measurePreserving_snd (μ:=m) (ν:=m))
  have hm := (measurePreserving_pi _ _ hs).comp
    (measurePreserving_arrowProdEquivProdArrow (Fin 2 → ℝ) (Fin 2 → ℝ) (Site d N)
      (fun _ => m) (fun _ => m)).symm
  convert hm using 1
  funext p y
  by_cases h : responseRadius x y≤r <;> simp [readBallField,select,h] <;> rfl

theorem readBall_mean_continuous (x : Site d N) (r : ℕ) (F : Field d N → ℝ) (hF : Continuous F) :
    Continuous (fun g => ∫ h, F (readBallField x r g h) ∂squareFieldLaw (Site d N) 1) := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let K := Icc (fun (_ : Site d N) (_ : Fin 2) => (-1:ℝ)) (fun _ _ => 1)
  have hk : ∀ᵐ g ∂ν, g∈K := by
    filter_upwards [ae_field_in_square (Site d N) (by norm_num : 0<(1:ℝ))] with g hg
    exact ⟨fun i j => (hg i j).1,fun i j => (hg i j).2⟩
  have hr : Continuous (fun p : Field d N × Field d N => readBallField x r p.1 p.2) := by
    apply continuous_pi
    intro y;by_cases h : responseRadius x y≤r
    · simp only [readBallField,if_pos h];exact (continuous_apply y).comp continuous_fst
    · simp only [readBallField,if_neg h];exact (continuous_apply y).comp continuous_snd
  have H := continuous_parametric_integral_of_continuous (μ:=ν)
    (f:=fun g h => F (readBallField x r g h)) (hF.comp hr) (show IsCompact K from isCompact_Icc)
  rwa [Measure.restrict_eq_self_of_ae_mem hk] at H

theorem readBall_nonnegative_moment (x : Site d N) (r p : ℕ) (F : Field d N → ℝ)
    (hF : Continuous F) (h₀ : ∀ g,0≤F g) :
    let ν := squareFieldLaw (Site d N) 1
    (∫ g, (∫ h, F (readBallField x r g h) ∂ν)^p ∂ν) ≤ ∫ g, (F g)^p ∂ν := by
  let ν := squareFieldLaw (Site d N) 1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_squareFieldLaw _ (by norm_num)
  let f (g h : Field d N) := F (readBallField x r g h)
  have hc (g : Field d N) : Continuous (f g) := by
    apply hF.comp
    apply continuous_pi
    intro y;by_cases h : responseRadius x y≤r <;> simp [readBallField,h,continuous_const,continuous_apply]
  have hj (g : Field d N) : (∫ h, f g h ∂ν)^p ≤ ∫ h, (f g h)^p ∂ν :=
    (convexOn_pow (𝕜:=ℝ) p).map_integral_le (continuous_pow p).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall (fun h => h₀ _)) (integrable_continuous_square (by norm_num) (hc g))
      (integrable_continuous_square (by norm_num) ((hc g).pow p))
  have hp := readBallField_measurePreserving x r (by norm_num : 0<(1:ℝ))
  change MeasurePreserving (fun z : Field d N × Field d N => readBallField x r z.1 z.2) (ν.prod ν) ν at hp
  have hi : Integrable (fun z : Field d N × Field d N => (f z.1 z.2)^p) (ν.prod ν) :=
    hp.integrable_comp_of_integrable (integrable_continuous_square (by norm_num) (hF.pow p))
  have he : (∫ g, ∫ h, (f g h)^p ∂ν ∂ν) = ∫ g, (F g)^p ∂ν := by
    rw [← integral_prod _ hi]
    change (∫ z, (F (readBallField x r z.1 z.2))^p ∂ν.prod ν)=_
    conv_rhs => rw [← hp.map_eq]
    exact (integral_map hp.aemeasurable (hF.pow p).aestronglyMeasurable).symm
  apply le_trans _ he.le
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun g => pow_nonneg (integral_nonneg fun h => h₀ _) _))
    hi.integral_prod_left (Filter.Eventually.of_forall hj)

end
end RFHeisenberg
