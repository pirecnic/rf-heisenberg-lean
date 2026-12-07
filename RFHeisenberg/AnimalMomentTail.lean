import RFHeisenberg.AnimalLayerCake
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # The one-site moment hypothesis in (G.1) and its threshold envelope -/

namespace RFHeisenberg.Chaining
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

def momentEnvelope (ε p v : ℝ) := min 1 ((ε/v)^p)

theorem site_moment_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : Ω → ℝ) (hm : Measurable W) {p ε v : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hv : 0 < v)
    (hW : eLpNorm W (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ε) :
    μ {ω | v < W ω} ≤ ENNReal.ofReal (momentEnvelope ε p v) := by
  rw [momentEnvelope, ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
  have hsub : {ω | v < W ω} ⊆ {ω | ENNReal.ofReal v ≤ ‖W ω‖ₑ} := by
    intro ω hω
    change ENNReal.ofReal v ≤ ‖W ω‖ₑ
    change v < W ω at hω
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _))
  have htail := meas_ge_le_mul_pow_eLpNorm_enorm μ (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hv).ne' (by simp)
  rw [ENNReal.toReal_ofReal hp.le] at htail
  apply ((measure_mono hsub).trans htail).trans
  calc
    _ ≤ (ENNReal.ofReal v)⁻¹^p * (ENNReal.ofReal ε)^p :=
      mul_le_mul_left' (ENNReal.rpow_le_rpow hW hp.le) _
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos hv, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hv.le) hp.le,
        ENNReal.ofReal_rpow_of_nonneg hε.le hp.le, ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow (by positivity) hε.le, div_eq_inv_mul]

/-- Exact integrability of the envelope is needed to convert the real
integral estimate to a lintegral, which is what Tonelli produces. -/
theorem lintegral_moment_envelope {ε p d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hp : d < p) :
    (∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal ((momentEnvelope ε p v)^(1/d))) ≤
      ENNReal.ofReal (p/(p-d)*ε) := by
  let f (v : ℝ) := (momentEnvelope ε p v)^(1/d)
  have hpos (v : ℝ) (hv : 0 < v) : 0 ≤ momentEnvelope ε p v :=
    le_min zero_le_one (Real.rpow_nonneg (div_nonneg hε.le hv.le) _)
  have hlow (v : ℝ) (hv : v ∈ Ioc 0 ε) : f v = 1 := by
    have hratio : 1 ≤ ε/v := (one_le_div hv.1).mpr hv.2
    simp [f, momentEnvelope, min_eq_left (Real.one_le_rpow hratio (hd.trans hp).le)]
  have hhigh (v : ℝ) (hv : v ∈ Ioi ε) : f v = ε^(p/d)*v^(-(p/d)) := by
    have hv0 := hε.trans hv
    have hratio : ε/v ≤ 1 := (div_le_one hv0).mpr hv.le
    dsimp [f,momentEnvelope]
    rw [min_eq_right (Real.rpow_le_one (by positivity) hratio (hd.trans hp).le),
      ← Real.rpow_mul (by positivity), ← div_eq_mul_one_div, Real.div_rpow hε.le hv0.le,
      Real.rpow_neg hv0.le, div_eq_mul_inv]
  have hl : IntegrableOn f (Ioc 0 ε) := (integrableOn_congr_fun hlow measurableSet_Ioc).mpr
    (integrableOn_const measure_Ioc_lt_top.ne)
  have hr : IntegrableOn f (Ioi ε) := (integrableOn_congr_fun hhigh measurableSet_Ioi).mpr
    (((integrableOn_Ioi_rpow_iff hε).mpr (by have h := (one_lt_div hd).mpr hp; linarith :
      -(p/d) < -1)).const_mul _)
  have hf : IntegrableOn f (Ioi 0) := Ioc_union_Ioi_eq_Ioi hε.le ▸ hl.union hr
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using Real.rpow_nonneg (hpos v hv) _
  rw [← ofReal_integral_eq_lintegral_ofReal hf hnn]
  exact ENNReal.ofReal_le_ofReal (animal_threshold_integral hd hp hε hpos (fun _ _ => le_rfl))

end
end RFHeisenberg.Chaining
